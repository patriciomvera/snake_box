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
private def s39140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 7969885230639977381902) (lf 57349)) (node (lf 1368103) (lf 1144037459110920259) (lf 1368103) (lf 1368103)) (node (lf 5167996939) (lf 1144009971320078382) (lf 5167996939) (lf 5167996939)) (node (lf 1908905) (lf 1130512369127571492) (lf 1908905) (lf 1908905))) (node (node (lf 13356032135) (lf 711654507528044572) (lf 972859988790345750) (lf 13356032135)) (node (lf 61026049810471) (lf 1080969474154692636) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308436063285182484) (lf 9298122895628379537484) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7986913395) (lf 1071957876786708536) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 1144001175226966046) (lf 1071964470836232240) (lf 10134659219)) (node (lf 7986274327) (lf 9371810767442782191646) (lf 7986274327) (lf 7986274327)) (node (lf 6510321741) (lf 1071941932593037320) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 1099009161364930670) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537050976269) (lf 963869282075697204) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592303) (lf 139654084231294) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 1130538755930636302) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 828739301008605196) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3375457) (lf 6125057704176870785044) (lf 1204363)) (node (lf 101716168319113) (lf 711654508266242076) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947084) (lf 9298023803242437673012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 891803996086911014) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624254603) (lf 89620667285532) (lf 1044925280483147812) (lf 13624254603)) (node (lf 1071961176664227982) (lf 9371909845535072895004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 139654083887182) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 1130537660042870852) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626117) (lf 123156577935456) (lf 972878680488017976) (lf 99516339626117)) (node (lf 499763) (lf 9371954882630858309662) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 85221546786828) (lf 1826911) (lf 1826911)) (node (lf 8389402689) (lf 738665111048454152) (lf 8389402689) (lf 8389402689))) (node (node (lf 10551960965571011592206) (lf 1008911880586788928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 864785691690139692) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 882790749048438804) (lf 16443580645) (lf 16443580645)) (node (lf 3309873) (lf 7969885229540465754124) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3506539) (lf 8560117993903508357140) (lf 4630814725)) (node (lf 15772016811) (lf 1144006674798854172) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806791) (lf 1080987067951611956) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127393965) (lf 101165472088112) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537246853) (lf 1144021518205829148) (lf 8781541981979301953572) (lf 10537246853)) (node (lf 64325255864357) (lf 1134999475678314526) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288983) (lf 16844980251) (lf 6510288983) (lf 6510288983)) (node (lf 16577781975) (lf 138003205521488) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838725143) (lf 94568939372588) (lf 8781695121958818873412) (lf 5838725143)) (node (lf 1466539) (lf 131953073651758) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 1071941932861472780) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 5534662810227242549260) (lf 3547567) (lf 3547567))) (node (node (lf 1581213) (lf 1008918479804039244) (lf 1581213) (lf 1581213)) (node (lf 6778626117) (lf 9298122878036193493036) (lf 6778626117) (lf 6778626117)) (node (lf 7449927719) (lf 1130534358286712852) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 6051207674188580175886) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 8560036930209727168534) (lf 4764803079)) (node (lf 103915460010125) (lf 8264925057125391384604) (lf 103915460010125) (lf 103915460010125)) (node (lf 679955) (lf 1144019866924728384) (lf 679955) (lf 679955)) (node (lf 140203773485231) (lf 138004682096688) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593105863866925062) (lf 918841536971112478) (lf 882796791798988838) (lf 9961593105863866925062)) (node (lf 134702591025301) (lf 9297942726354516951070) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827037) (lf 85221278351368) (lf 1827037) (lf 1827037)) (node (lf 135255501242552) (lf 1130538760896692312) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 5972860937) (lf 95668451000366) (lf 9076861061328427384936) (lf 5972860937)) (node (lf 8389107757) (lf 1008918477992099916) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 137998239137806) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 7305577262904345001996) (lf 3375389) (lf 3375389))) (node (node (lf 10773348927598900822020) (lf 1008923970718318659) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13356277897) (lf 7527136368864564609070) (lf 13356277897) (lf 13356277897)) (node (lf 197919140266084) (lf 137998776270870) (lf 197919140266084) (lf 197919140266084)) (node (lf 3211591) (lf 7231871352502177021966) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 90119) (lf 3359063) (lf 1107963581578215438) (lf 90119)) (node (lf 127004935774343) (lf 139654084190334) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679437) (lf 9371909855430677545006) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 137999715794980) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520455) (lf 878296495806578716) (lf 747687701318516772) (lf 11342520455)) (node (lf 91277957943850287122169870) (lf 8265060165114212745244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587207) (lf 9371954907919625748556) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880275) (lf 891820488761327684) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 95668787241006) (lf 118753162035248) (lf 14161207443)) (node (lf 11437512781245633052694) (lf 9298077834343338311710) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1024093) (lf 1107970729612066824) (lf 1024093) (lf 1024093)) (node (lf 2089087) (lf 1130538762775740532) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606860) (lf 131954483036212) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516127) (lf 783720898397323308) (lf 516127) (lf 516127)) (node (lf 8929278100447367282850) (lf 738675560972320788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 972854491231944716) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3514795) (lf 738671708118220820) (lf 1597587)) (node (lf 1044936279962468516) (lf 9297870667660967264284) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871693) (lf 1080976072835170356) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 972868789379727398) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143932939) (lf 963856087936163868) (lf 1107975676205858852) (lf 42333143932939)) (node (lf 167130062790702) (lf 1135039057962696732) (lf 167130062790702) (lf 167130062790702)) (node (lf 135804116164759) (lf 9371954913417183887446) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980596) (lf 972886381565771846) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966046916740) (lf 16107724968) (lf 9076861034940148318264) (lf 98966046916740)) (node (lf 1007679) (lf 783720904437121068) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 882790748511567884) (lf 6510338079) (lf 6510338079)) (node (lf 211114554818624) (lf 7969822176946659196936) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 10671546511) (lf 131954483134528) (lf 10671546511) (lf 10671546511)) (node (lf 12953575609) (lf 9298023798844391161900) (lf 12953575609) (lf 12953575609)) (node (lf 15906676933) (lf 1130512368053829652) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 1044912086343876620) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3309933) (lf 882786896194338836) (lf 13221568645)) (node (lf 26941055131661) (lf 7527046286976412385308) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197523471) (lf 1144046258828066868) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 138001863180336) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758603405) (lf 774706001822973982) (lf 1071946878650286116) (lf 13758603405)) (node (lf 93091568025198314593337380) (lf 7527046288075924013086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777879) (lf 698134917183275016) (lf 1777879) (lf 1777879)) (node (lf 16577896633) (lf 138004547862608) (lf 16577896633) (lf 16577896633))) (node (node (lf 963857191810515078) (lf 1008900880973979692) (lf 1098987168514834502) (lf 963857191810515078)) (node (lf 2056363) (lf 963869287578779700) (lf 2056363) (lf 2056363)) (node (lf 6510321745) (lf 1107970729880502284) (lf 6510321745) (lf 6510321745)) (node (lf 3293449) (lf 6789041407241773760524) (lf 3293449) (lf 3293449))) (node (node (lf 123158188507292) (lf 1135019269370642508) (lf 123158188507292) (lf 123158188507292)) (node (lf 1026932878448541828) (lf 9371954890327439704108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040927463) (lf 747682760361295894) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 675618014800035854) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 82468741185558) (lf 2617434119)) (node (lf 1062952877763674276) (lf 7084360458003596869660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7852466259) (lf 9371909865326282195008) (lf 7852466259) (lf 7852466259)) (node (lf 1080995317913796782) (lf 138005219033136) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11745222791) (lf 963857187447791646) (lf 891803991053746214) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 810734799580200990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810587) (lf 882790748243132424) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 1130534363923857512) (lf 1040507) (lf 1040507))) (node (node (lf 1261056275651919880) (lf 131954482987054) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559213) (lf 117659019165774) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 891797947900542990) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 738667307924226060) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 1135024764781297750) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638143173) (lf 1080969475362652206) (lf 15638143173) (lf 15638143173)) (node (lf 24160051302) (lf 1062934734277804054) (lf 24160051302) (lf 24160051302)) (node (lf 3375437) (lf 1044913185855242254) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 6124994653782087483412) (lf 1138821)) (node (lf 1035920284480454790) (lf 1144052852273938499) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 1135039059170656302) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1071946881670430756) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 810737553593761820) (lf 7969741127546529169444) (lf 11342520453)) (node (lf 105015105872015) (lf 963856087936253980) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426781003799) (lf 1008923970718318670) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389566579) (lf 972885282054144068) (lf 8389566579) (lf 8389566579))) (node (node (lf 172051) (lf 105564391891008) (lf 1062968266563715120) (lf 172051)) (node (lf 466997) (lf 1134993975838097438) (lf 466997) (lf 466997)) (node (lf 8389369885) (lf 698139315498287116) (lf 8389369885) (lf 8389369885)) (node (lf 1148555360443678942) (lf 6789068426640514777096) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14832345237) (lf 1144013269854871604) (lf 14832345237) (lf 14832345237)) (node (lf 8523341855) (lf 7084360466799689891884) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 85222083657748) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 7305739392490930634764) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 747678907372978196) (lf 1409359877)) (node (lf 1400875) (lf 810740302372831260) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 1008905279020580916) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823949) (lf 1062940781927301158) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887652997285959254020) (lf 131952335355932) (lf 8781478931584518651940) (lf 9887652997285959254020)) (node (lf 942131) (lf 783718704742776862) (lf 942131) (lf 942131)) (node (lf 8191327264458147414166) (lf 1135039062526099552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 1062958374113345606) (lf 8523800679) (lf 8523800679))) (node (node (lf 188435) (lf 139649252352126) (lf 9002902928456405270596) (lf 188435)) (node (lf 1548467) (lf 1008900885806055468) (lf 1548467) (lf 1548467)) (node (lf 8523604047) (lf 85221547048972) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 7969885227341442498568) (lf 3219847) (lf 3219847))) (node (node (lf 105014031999119) (lf 1144019869408149568) (lf 105014031999119) (lf 105014031999119)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1130522263658627092) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 8707908114877520871436) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 1044916484390387732) (lf 11074183301)) (node (lf 33538393350157) (lf 1080958479038251036) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644899552838074382) (lf 8265060184905422045248) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503584176538450182222) (lf 16844980272) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 112711552966797) (lf 810737553727979550) (lf 8781695104366632828964) (lf 112711552966797)) (node (lf 101716973740197) (lf 1080958479172468766) (lf 101716973740197) (lf 101716973740197)) (node (lf 761931) (lf 698139315229851656) (lf 761931) (lf 761931)) (node (lf 16443580633) (lf 135250333057104) (lf 16443580633) (lf 16443580633))) (node (node (lf 963857191810515078) (lf 1144008871808360492) (lf 9076861042636729712710) (lf 963857191810515078)) (node (lf 4362575925) (lf 1144013272673927220) (lf 4362575925) (lf 4362575925)) (node (lf 15101305049) (lf 666610818430959630) (lf 15101305049) (lf 15101305049)) (node (lf 3162383) (lf 7969633027961332547596) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 117653516173379) (lf 1368227) (lf 1368227)) (node (lf 12027664488512300269574) (lf 7084360467899201519662) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577847527) (lf 828747553654112278) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 7231862345302922264590) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 7969822184643240591382) (lf 10134560903)) (node (lf 1433647) (lf 8264952078723155656732) (lf 1433647) (lf 1433647)) (node (lf 7852466245) (lf 1135039060378615872) (lf 7852466245) (lf 7852466245)) (node (lf 132507192107241) (lf 1130512370469748792) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783713206178758790) (lf 131952335372318) (lf 8560262118987189125158) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 9297969747952281223198) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826971) (lf 85221278613512) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 1071986464089030764) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 864790095440904244) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 1008923975550238806) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 972862741193359374) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 8560027917512914272268) (lf 3440927) (lf 3440927))) (node (node (lf 99517413499013) (lf 1144031961552699459) (lf 99517413499013) (lf 99517413499013)) (node (lf 127557845958852) (lf 8265060175009817395246) (lf 127557845958852) (lf 127557845958852)) (node (lf 1908967) (lf 1098963531296833558) (lf 1908967) (lf 1908967)) (node (lf 3408207) (lf 8560117990604973473806) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 675621313334919188) (lf 1138823)) (node (lf 128104447402149) (lf 6420178592157042720796) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 864790089736650804) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478797) (lf 828753601303609382) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5033271307) (lf 878307490923020316) (lf 882795691481890852) (lf 5033271307)) (node (lf 855780147877691534) (lf 1144000075715428380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103366625961301253300994070) (lf 131956428505166) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936101522781798452) (lf 1130533261996294212) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 172037) (lf 11274928163) (lf 882806687403638840) (lf 172037)) (node (lf 12953526453) (lf 9298122870339612098590) (lf 12953526453) (lf 12953526453)) (node (lf 16980353229) (lf 1130485979237498892) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 6789077433839769534472) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414155484147122316) (lf 105558351306816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 1080962878158569516) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 828747553519894548) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 7305793435686459179020) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3260777) (lf 1062930883168043028) (lf 2483134469)) (node (lf 11745468587) (lf 963862689703706652) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 8265105214304626065460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1098969578946330662) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988683) (lf 1134992876326379548) (lf 8560172045895129923620) (lf 11610988683)) (node (lf 1089970077883973778) (lf 92369580572702) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9076798001593970114710) (lf 137997836312584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783987) (lf 1098987171132375110) (lf 17114783987) (lf 17114783987))) (node (node (lf 188423) (lf 864785697394393132) (lf 1071964470836330564) (lf 188423)) (node (lf 1564851) (lf 918829992770109486) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 1044920335097200652) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 1107960283043332104) (lf 3350935) (lf 3350935))) (node (node (lf 15100797085) (lf 112163272900684) (lf 15100797085) (lf 15100797085)) (node (lf 1630403) (lf 1135001672419491884) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1062934734143586324) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 6789068429939049660430) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3252619) (lf 738672805482364950) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 7084333436405832597532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 184724396580942) (lf 963875879145553984) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192090799) (lf 138004279394352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43433863536647) (lf 864780749256523806) (lf 91264834207782) (lf 43433863536647)) (node (lf 103916265447589) (lf 7084333437505344225310) (lf 103916265447589) (lf 103916265447589)) (node (lf 680011) (lf 1130485978969063432) (lf 680011) (lf 680011)) (node (lf 135256306680024) (lf 1062968269717995608) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 3825393673) (lf 864786790463569966) (lf 1099005860212703312) (lf 3825393673)) (node (lf 4094074925) (lf 1008911880922333248) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 738668412469018638) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 5534689831825006821388) (lf 3408153) (lf 3408153))) (node (node (lf 29140078338053) (lf 138546787237955) (lf 29140078338053) (lf 29140078338053)) (node (lf 14430036103) (lf 8264952088618760306734) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 891797948437413910) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 8560027918612425900046) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 3244417) (lf 9076626829067826954262) (lf 11208351879)) (node (lf 26941189316623) (lf 7527136358968959959068) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852302357) (lf 1135019264605536332) (lf 7852302357) (lf 7852302357)) (node (lf 16175186156) (lf 1044936279022436408) (lf 16175186156) (lf 16175186156))) (node (node (lf 1155209) (lf 1134996726899245086) (lf 891820483057057840) (lf 1155209)) (node (lf 7986421799) (lf 7896071241543333707806) (lf 7986421799) (lf 7986421799)) (node (lf 1663131) (lf 1044920334828765192) (lf 1663131) (lf 1663131)) (node (lf 8389566557) (lf 1108015258624950299) (lf 8389566557) (lf 8389566557))) (node (node (lf 1302683) (lf 918841538447507508) (lf 1302683) (lf 1302683)) (node (lf 16980091037) (lf 131956429095008) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 1130533258372415502) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 747674509326467084) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113757855906) (lf 131956429316192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127557845958792) (lf 963865983540903982) (lf 127557845958792) (lf 127557845958792)) (node (lf 15638241449) (lf 137999715532836) (lf 15638241449) (lf 15638241449)) (node (lf 3244369) (lf 8560172033800502018062) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3473749) (lf 972855590743834638) (lf 90117)) (node (lf 10847144907794593103878) (lf 138554572562556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772262603) (lf 8265105211006091182126) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 90165322481691) (lf 1925227) (lf 1925227))) (node (node (lf 7305658333200028598407) (lf 878288799225069596) (lf 1044917583902015510) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 9298023790048298139676) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308438262308438036) (lf 9371909871923351961676) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 16577896691) (lf 1130534360702631992) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 108857020432432) (lf 12013707411)) (node (lf 11437260579666500304918) (lf 918821190637289502) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 8389402717) (lf 1130534357481406472) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 1130537662861443182) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478020865789331144716) (lf 1008905283517022260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 1144052855092527228) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 698140415546802196) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 882782497342357516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3408225) (lf 738671705970737172) (lf 1335435)) (node (lf 128105521160357) (lf 7895918118056491204636) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939107644646129676) (lf 9371810779537410097204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091627) (lf 1130512369261789222) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 85767142006812) (lf 1062939679261065252) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 1080987066340999196) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441649815) (lf 1144052852273938510) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 1130538759554515012) (lf 16980549813) (lf 16980549813))) (node (node (lf 810733704834072708) (lf 123158389915744) (lf 1044936275599687736) (lf 810733704834072708)) (node (lf 499755) (lf 1135039058096914462) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 137998104920076) (lf 6510338135) (lf 6510338135)) (node (lf 211114689265760) (lf 747672310303211528) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 10551960982613777399830) (lf 1008911876090257472) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575921) (lf 7896071249239915102252) (lf 4362575921) (lf 4362575921)) (node (lf 15638241477) (lf 1130511268542185492) (lf 15638241477) (lf 15638241477)) (node (lf 3326257) (lf 8560181039900245147660) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9463472261) (lf 3539307) (lf 8707691946493453205524) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 6420241642551826022428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 9298167918430513791028) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167116) (lf 101163324604464) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11610988677) (lf 92369916772382) (lf 972867685371740196) (lf 11610988677)) (node (lf 64325524299797) (lf 1144006674933071902) (lf 64325524299797) (lf 64325524299797)) (node (lf 794713) (lf 129752774959212) (lf 794713) (lf 794713)) (node (lf 1144050111280365782) (lf 127553751547984) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118208171532435) (lf 107213927071788) (lf 9076861041537218084932) (lf 118208171532435)) (node (lf 1466523) (lf 1144009974139043886) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1130534357749841932) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 6051171644292049518604) (lf 3178761) (lf 3178761))) (node (node (lf 1843357) (lf 131955087138892) (lf 1843357) (lf 1843357)) (node (lf 11953940561512599404548) (lf 9371909854331165917228) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798663) (lf 1130537656821645332) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 675618012652552206) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 828744798566744086) (lf 1543626759)) (node (lf 130304812884133) (lf 1080959578549895196) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309215443) (lf 8265105220901695832128) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 134150821412912) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105864873598982) (lf 86866653634590) (lf 7969876236634862157862) (lf 9961593105864873598982)) (node (lf 103915996881045) (lf 9371729702649489375262) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 137997836484616) (lf 1810643) (lf 1810643)) (node (lf 134155989614776) (lf 1062977065811017832) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 5973155861) (lf 107214061289518) (lf 9076870070726705397868) (lf 5973155861)) (node (lf 8389107741) (lf 131955086917708) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 828747553117241358) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 6051207673089068548108) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414894044026257412) (lf 131955757965398) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638143175) (lf 864786791201767470) (lf 15638143175) (lf 15638143175)) (node (lf 197919140266084) (lf 972859991139221526) (lf 197919140266084) (lf 197919140266084)) (node (lf 3227975) (lf 828740400520232974) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548871) (lf 3408215) (lf 8560262105793049591822) (lf 548871)) (node (lf 783718705347707014) (lf 139654083887171) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388921925) (lf 1080987067548958766) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 972867689868099620) (lf 15906726091) (lf 15906726091))) (node (node (lf 1122439) (lf 783715955829489692) (lf 7231871364596804927524) (lf 1122439)) (node (lf 91277957943849737030778894) (lf 1080976071224557596) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426915254343) (lf 1135039061183922252) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 1130512371275055172) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 107214062026798) (lf 127550328799280) (lf 7748434236364146507923)) (node (lf 11437512784544570589206) (lf 9371864810638310735902) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 761885) (lf 1130538755527983112) (lf 761885) (lf 761885)) (node (lf 8523800687) (lf 5534689829625983565832) (lf 8523800687) (lf 8523800687))) (node (node (lf 85837127663780156267462668) (lf 1135006073083625524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1040447) (lf 8264925065921484406828) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 747682760227078164) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 1044912086343614476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7969732111551181389844) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 9371657643955939688476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629957) (lf 9298077846437966217268) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 1130522264866586662) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42333143932933) (lf 963877533110681628) (lf 7305739405685070168100) (lf 42333143932933)) (node (lf 167130062790700) (lf 1144046257217454108) (lf 167130062790700) (lf 167130062790700)) (node (lf 122609976533143) (lf 1135039061855010902) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 1044943975603830854) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 138549740724348) (lf 891820483728162884) (lf 810733704834072708)) (node (lf 417835) (lf 918828893258481708) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 1130511268005314572) (lf 6376054863) (lf 6376054863)) (node (lf 3162371) (lf 7969876220142187741192) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 1135012670153392192) (lf 12819095703) (lf 12819095703)) (node (lf 12953559225) (lf 9371810775139363586092) (lf 12953559225) (lf 12953559225)) (node (lf 15906676901) (lf 85222083919892) (lf 15906676901) (lf 15906676901)) (node (lf 3506485) (lf 1062926485121794060) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 8781532965983954173972) (lf 10000375941)) (node (lf 24741897609229) (lf 774704903049543708) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 9372080995515052818484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 108862053597232) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 878296495940796446) (lf 1098968476817162276) (lf 13758734477)) (node (lf 93091568025198314593337364) (lf 774706002561171486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843417) (lf 1130480481410842632) (lf 1843417) (lf 1843417)) (node (lf 16577798361) (lf 130852286480464) (lf 16577798361) (lf 16577798361))) (node (node (lf 117658348609682) (lf 131952939393068) (lf 1107994367903793222) (lf 117658348609682)) (node (lf 2056347) (lf 1008905283852566580) (lf 2056347) (lf 2056347)) (node (lf 6510288977) (lf 1130538755796418572) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 7231763265011608305676) (lf 3326217) (lf 3326217))) (node (node (lf 303139) (lf 1144026466477916236) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1135039059036438572) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1130494776001740822) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 6125057700878335901710) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 1044917583901753366) (lf 4764917767)) (node (lf 1062944631225090188) (lf 7527082315773431414812) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7852417093) (lf 1080987068756918336) (lf 7852417093) (lf 7852417093)) (node (lf 1144046262788374702) (lf 882806692436803640) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 11745353871) (lf 963877533244899358) (lf 7969885243834116915238) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 7896017198347805163550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 1130511267736879112) (lf 1827027) (lf 1827027)) (node (lf 1007723) (lf 1099005862830047336) (lf 1007723) (lf 1007723))) (node (node (lf 1261056277933637652) (lf 1135002774548742190) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953559197) (lf 123156577386574) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 1130512367651176462) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 6789140486433576091660) (lf 3522845) (lf 3522845))) (node (node (lf 99517145063557) (lf 1135024762163740739) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564237449) (lf 9298023799943902789678) (lf 14564237449) (lf 14564237449)) (node (lf 24160051300) (lf 1130533258909286422) (lf 24160051300) (lf 24160051300)) (node (lf 3391821) (lf 1071934784022118414) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 675621311187435540) (lf 1204357)) (node (lf 1035923583015338118) (lf 1144052856904466556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140421) (lf 1144046258425413678) (lf 51132727140421) (lf 51132727140421)) (node (lf 15772246187) (lf 1107975678689460260) (lf 15772246187) (lf 15772246187))) (node (node (lf 1384585) (lf 810733699330375708) (lf 8560036937906308562980) (lf 1384585)) (node (lf 131404458746023) (lf 1008892084881047580) (lf 131404458746023) (lf 131404458746023)) (node (lf 65427317907527) (lf 131955757334606) (lf 65427317907527) (lf 65427317907527)) (node (lf 7852679221) (lf 1044942876092203076) (lf 7852679221) (lf 7852679221))) (node (node (lf 1946329107) (lf 107215269986368) (lf 1071984262045827120) (lf 1946329107)) (node (lf 532537) (lf 1144001175227056158) (lf 532537) (lf 532537)) (node (lf 15101305037) (lf 666609718919331852) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678910) (lf 666607517010395144) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12684861581) (lf 1144021519816441908) (lf 12684861581) (lf 12684861581)) (node (lf 12953575599) (lf 7527082324569524437036) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 81372115238932) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 828739302619283468) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 8560036929110215540756) (lf 2483101701)) (node (lf 3154485291) (lf 864783497901375516) (lf 3154485291) (lf 3154485291)) (node (lf 990904631520952460) (lf 131953475567668) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823917) (lf 1130533259983028262) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887797112474035109892) (lf 131951864864796) (lf 7305793448880598712356) (lf 9887797112474035109892)) (node (lf 12148170899) (lf 810740302507048990) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 1144046261780856928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 1130533262130511942) (lf 8523800663) (lf 8523800663))) (node (node (lf 2080563207) (lf 139651064332414) (lf 9076689904751377694788) (lf 2080563207)) (node (lf 1548459) (lf 131952939434028) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 137998105182220) (lf 6375989279) (lf 6375989279)) (node (lf 3293443) (lf 8560181037701221892104) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140077751713934) (lf 1144019866924638272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 1080976072298299436) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1044916484389953556) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 8781695091172493295628) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3195253) (lf 8560262109091584475156) (lf 13221666949)) (node (lf 59926672416781) (lf 9297933718055750565916) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 1080976073640476736) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584176538450182190) (lf 118757658394672) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7527046286980775231620) (lf 810734798842003486) (lf 9003056033251550101540) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 9297933719155262193694) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007709) (lf 666607519896076296) (lf 1007709) (lf 1007709)) (node (lf 16443580601) (lf 138005219033168) (lf 16443580601) (lf 16443580601))) (node (node (lf 1543675913) (lf 810743601377476654) (lf 1044953867785797712) (lf 1543675913)) (node (lf 4362575917) (lf 918839888374759488) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095064) (lf 698140415144149006) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211535) (lf 8559928838321111941132) (lf 3211535) (lf 3211535))) (node (node (lf 1400995) (lf 123151745400899) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 7527082325669036064814) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 828744803063103510) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 7305649321597894688782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 8560117995003019984918) (lf 11208302727)) (node (lf 26941189349415) (lf 1080962877084827676) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973254165) (lf 1144046259633373248) (lf 5973254165) (lf 5973254165)) (node (lf 132507124990184) (lf 101165472284728) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9597722761) (lf 131951999082526) (lf 9076861025044543668262) (lf 9597722761)) (node (lf 3825623079) (lf 9371756724247253647390) (lf 3825623079) (lf 3825623079)) (node (lf 2056403) (lf 137997836746760) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 1130534364192292972) (lf 2056427) (lf 2056427))) (node (node (lf 237595) (lf 864790088998453300) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 131955758006358) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 1044920335231418382) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 6789149493632830849036) (lf 3473695) (lf 3473695))) (node (node (lf 125906229502117) (lf 1144031966183538774) (lf 125906229502117) (lf 125906229502117)) (node (lf 118760544960648) (lf 1080976072432517166) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175145189) (lf 1130538756467507222) (lf 16175145189) (lf 16175145189)) (node (lf 3457359) (lf 7305793436785970806798) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 7969669061156398088212) (lf 1204359)) (node (lf 101716168335497) (lf 6641539521041959993372) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625468997) (lf 7896071253637961613364) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792478765) (lf 1130504672680280102) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885804043) (lf 918823944650850332) (lf 891802890870849572) (lf 2885804043)) (node (lf 1071961176664260774) (lf 8265105201110486532124) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 1135030259721961550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549875) (lf 1071964473856475204) (lf 16980549875) (lf 16980549875))) (node (node (lf 434197) (lf 11275624526) (lf 8560172056890246201400) (lf 434197)) (node (lf 12416622761) (lf 9371909846634584522782) (lf 12416622761) (lf 12416622761)) (node (lf 14832738461) (lf 738675560435449868) (lf 14832738461) (lf 14832738461)) (node (lf 8523849825) (lf 675614716265152520) (lf 8523849825) (lf 8523849825))) (node (node (lf 1302559) (lf 107215269249088) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 9297969755648862617644) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 828743703551475732) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 8560172032700990390284) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 1071938082557001748) (lf 4630618117)) (node (lf 11611234443) (lf 1008898685977493532) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097415308) (lf 1080981570393391156) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590605) (lf 1130537658029604902) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472331) (lf 1135014318951071772) (lf 891802891542118436) (lf 13758472331)) (node (lf 1482805) (lf 963862689837924382) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 85221278965768) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 1130537660177088582) (lf 16577880279) (lf 16577880279))) (node (node (lf 712727) (lf 878307491996762156) (lf 8560262135479863541828) (lf 712727)) (node (lf 1564843) (lf 95668786544686) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 1130531059214909452) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 8560262102494514708488) (lf 3449251) (lf 3449251))) (node (node (lf 1581215) (lf 963882476215304259) (lf 1581215) (lf 1581215)) (node (lf 1663171) (lf 1144008871808450604) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1062930884175167508) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 7231790287708884205582) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 3309943) (lf 7305649325995941199894) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 7527055294175667142684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 184724396580940) (lf 1008911876090347584) (lf 184724396580940) (lf 184724396580940)) (node (lf 140203907735783) (lf 129752774836272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43433863667727) (lf 864777994370547742) (lf 7231952430489609371686) (lf 43433863667727)) (node (lf 103916265447573) (lf 7527055295275178770462) (lf 103916265447573) (lf 103916265447573)) (node (lf 679963) (lf 738675560167014408) (lf 679963) (lf 679963)) (node (lf 135256306679992) (lf 1130533263338471512) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5972877321) (lf 878307492130979886) (lf 1108013059601662032) (lf 5972877321)) (node (lf 4094074909) (lf 131954281611328) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 747682759824424974) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 6124985642184786214924) (lf 3424537) (lf 3424537))) (node (node (lf 10773132750418740527108) (lf 138551552344142) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575395639430) (lf 1080962878292787246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1130512368188047382) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 8781388847497343172622) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3277185) (lf 7305793441184017317910) (lf 13355835527)) (node (lf 61026184060967) (lf 864776895597117468) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262711205956) (lf 1144026463994495052) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16175186152) (lf 1130531062167699512) (lf 16175186152) (lf 16175186152))) (node (node (lf 9530605704) (lf 1134993975838007326) (lf 107757508788272) (lf 9530605704)) (node (lf 7986421783) (lf 8265006123018195828766) (lf 7986421783) (lf 7986421783)) (node (lf 9224371956932425629850) (lf 1130531058946473992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389566525) (lf 1108015261108060268) (lf 8389566525) (lf 8389566525))) (node (node (lf 1269907) (lf 98966985883700) (lf 1269907) (lf 1269907)) (node (lf 9298023808193998979228) (lf 1135030262674980960) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892515) (lf 1071941932995690510) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 8560036924712169029644) (lf 3195173) (lf 3195173))) (node (node (lf 8412490009117514285188) (lf 1135030262339436640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127557845942408) (lf 1008901980485697582) (lf 127557845942408) (lf 127557845942408)) (node (lf 1974505) (lf 828752501791981604) (lf 1974505) (lf 1974505)) (node (lf 3293521) (lf 8707745986390446866446) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 1044913185855504398) (lf 286725)) (node (lf 96218610196615) (lf 138554572243011) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 1080981569990737966) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 90170356006948) (lf 7449976939) (lf 7449976939))) (node (node (lf 1122313) (lf 92369916755996) (lf 1107967979624726550) (lf 1122313)) (node (lf 61026049777679) (lf 9371810766343270563868) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262711091220) (lf 1080987069562224716) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16443662547) (lf 1098979474550980664) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 94569275613228) (lf 1044943972181000240) (lf 14161191059)) (node (lf 11437512784544570687526) (lf 7896125284738862252062) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 6510321693) (lf 1098963530357309448) (lf 6510321693) (lf 6510321693)) (node (lf 1139548160517701820) (lf 1108016360619688046) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10478164980977407000588) (lf 1008905279020490804) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523358271) (lf 7084333445201925619756) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 675621316220600340) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 891789696731316236) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3440993) (lf 6789140490831622602772) (lf 1597579)) (node (lf 128104447385737) (lf 8264852999531353325596) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 7896125296833490157620) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 91269867634726) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1155085) (lf 107212853329948) (lf 1071946878650023972) (lf 1155085)) (node (lf 167129056133164) (lf 9298167905236374257692) (lf 167129056133164) (lf 167129056133164)) (node (lf 135804250415255) (lf 1080987070233313366) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 108862053679174) (lf 16443547829) (lf 16443547829))) (node (node (lf 85771907383428) (lf 16107503651) (lf 1071957873766563896) (lf 85771907383428)) (node (lf 1007677) (lf 1144046257351671838) (lf 1007677) (lf 1007677)) (node (lf 6510338127) (lf 828747552983023628) (lf 6510338127) (lf 6510338127)) (node (lf 211114689265728) (lf 1062924286098276360) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 10551960982613777399822) (lf 131954281570368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543153) (lf 8265006130714777223212) (lf 4362543153) (lf 4362543153)) (node (lf 15638241445) (lf 891794094777655316) (lf 15638241445) (lf 15638241445)) (node (lf 3375413) (lf 8781541968785162420236) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 9076626827968315326484) (lf 10000343173)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 9371954894725486215220) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167084) (lf 138001057775664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758472325) (lf 107213659291678) (lf 1044925280483409956) (lf 13758472325)) (node (lf 64324987297813) (lf 6641602572536254922782) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272279) (lf 138004682096667) (lf 15101272279) (lf 15101272279)) (node (lf 16577896681) (lf 138004279394384) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171532423) (lf 1008900880973791267) (lf 972886377069412422) (lf 118208171532423)) (node (lf 2056371) (lf 864790095776448564) (lf 2056371) (lf 2056371)) (node (lf 6510338137) (lf 1098963530625744908) (lf 6510338137) (lf 6510338137)) (node (lf 3211529) (lf 6124958620587021942796) (lf 3211529) (lf 3211529))) (node (node (lf 15101075613) (lf 1135019267223158860) (lf 15101075613) (lf 15101075613)) (node (lf 15369609413) (lf 1080987067414741036) (lf 15369609413) (lf 15369609413)) (node (lf 7986798631) (lf 1130538756333289492) (lf 7986798631) (lf 7986798631)) (node (lf 3244349) (lf 6789077437138304417806) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 882787994900496406) (lf 2617368583)) (node (lf 130303739076749) (lf 9297942725255005323292) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1080981571198697536) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374758) (lf 138005084799024) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671480971) (lf 107212987547678) (lf 8560172046994641551398) (lf 10671480971)) (node (lf 134702322458773) (lf 7084360459103108497438) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 828747552714588168) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 1130533264412213352) (lf 2056315) (lf 2056315))) (node (node (lf 5973155849) (lf 1008901984982138926) (lf 9076897092324469669996) (lf 5973155849)) (node (lf 95509714830349899516968988) (lf 1135019267558703180) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 876611) (lf 882790748645785614) (lf 876611) (lf 876611)) (node (lf 3440925) (lf 7305586270103599759372) (lf 3440925) (lf 3440925))) (node (node (lf 99517413531813) (lf 131955757334595) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564253833) (lf 7896071250339426730030) (lf 14564253833) (lf 14564253833)) (node (lf 197919140266084) (lf 1044920335768289302) (lf 197919140266084) (lf 197919140266084)) (node (lf 3293511) (lf 882783596853985294) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 8781623034677966864398) (lf 77978150488493595035746308)) (node (lf 1035923583082487970) (lf 139654084452478) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 44535388921869) (lf 9298167915131978907694) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726059) (lf 1044925283906158628) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342520453) (lf 783712101566103580) (lf 7305658340891777351716) (lf 11342520453)) (node (lf 96218744414351) (lf 9298077833243826683932) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 1144046260438679628) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 107762542051396) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 98967322124340) (lf 130849266335792) (lf 1220629)) (node (lf 1515577) (lf 963857187447881758) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 698136016963354636) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 6051198663690790535176) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10537312397) (lf 1135006070465912884) (lf 10537312397) (lf 10537312397)) (node (lf 4228243487) (lf 1080959579623637036) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 1130494775867523092) (lf 7315726437) (lf 7315726437)) (node (lf 3375405) (lf 1098955282677366796) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3162467) (lf 6789149498030877360148) (lf 1089541)) (node (lf 1044936279962468488) (lf 774711505353801756) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121509793800333) (lf 9371864822732938641460) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 1044926383417786406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217674757) (lf 1008895937198424092) (lf 828752496758816804) (lf 42334217674757)) (node (lf 1466419) (lf 9372080982320913285148) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1144046261109768278) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260759) (lf 1044943973456347206) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 98966516703364) (lf 138549740404803) (lf 7969885260326791331908) (lf 98966516703364)) (node (lf 94905178124558540946620442) (lf 94569274916908) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 891797947766325260) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 8560172030501967134728) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 1135012667535679552) (lf 14966579351) (lf 14966579351)) (node (lf 106115624304824) (lf 918828887218683948) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 137998642053140) (lf 16443547845) (lf 16443547845)) (node (lf 3522869) (lf 1107962482066587660) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 891794095449096212) (lf 11074117765)) (node (lf 26941055082509) (lf 7895981168451274506268) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 918839882334961728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324303) (lf 138001997414448) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95118293049477) (lf 783715955963707422) (lf 1107975676206120996) (lf 95118293049477)) (node (lf 93091568007182266614972436) (lf 7895981169550786134046) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 778333) (lf 698136016694919176) (lf 778333) (lf 778333)) (node (lf 16577798329) (lf 138004682096720) (lf 16577798329) (lf 16577798329))) (node (node (lf 117657878806662) (lf 131954482970668) (lf 8560262136579375169606) (lf 117657878806662)) (node (lf 9224227824150015983770) (lf 131953476304948) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12986944728738600517712) (lf 666610811988508686) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 7305550241306580729868) (lf 3195149) (lf 3195149))) (node (node (lf 319523) (lf 1144026463994478659) (lf 319523) (lf 319523)) (node (lf 56630687948871) (lf 1144046258291195948) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257863) (lf 85222217875478) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 738668407435853838) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 7305739397988488773654) (lf 4765048839)) (node (lf 1062952877763674252) (lf 810733700068573212) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5570600981) (lf 9298167925027583557696) (lf 5570600981) (lf 5570600981)) (node (lf 1144046262788341934) (lf 1130511270958104632) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96217938911371) (lf 1008895937332641822) (lf 972868784883367974) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 8264952079822667284510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827019) (lf 891797947497889800) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 1130537662458789992) (lf 2072827) (lf 2072827))) (node (node (lf 1261056277933637640) (lf 1135002771931029550) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 16980123837) (lf 16107503694) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 85221681266702) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 7305649320498383061004) (lf 3359007) (lf 3359007))) (node (node (lf 125906229469349) (lf 1135024766928781398) (lf 125906229469349) (lf 125906229469349)) (node (lf 15637979273) (lf 9371810776238875213870) (lf 15637979273) (lf 15637979273)) (node (lf 16175145191) (lf 1071941933532561430) (lf 16175145191) (lf 16175145191)) (node (lf 3457357) (lf 7231952417295469838350) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 6789077440436839301140) (lf 1335429)) (node (lf 101716168335525) (lf 756691609286066204) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 9372080992216517935150) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 91269867372582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 864780749122306076) (lf 8781397866791225835556) (lf 1138699)) (node (lf 131403384938639) (lf 131951864954908) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 1135024762163740750) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566517) (lf 1130531062973005892) (lf 8389566517) (lf 8389566517))) (node (node (lf 3557007381) (lf 112161461657676) (lf 1108015258624950320) (lf 3557007381)) (node (lf 4362543157) (lf 8265105202209998159902) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 1130484879725854732) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443547838) (lf 7969660047360073564168) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14832345229) (lf 918841539252813888) (lf 14832345229) (lf 14832345229)) (node (lf 12953575583) (lf 7896017206044386557996) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 137998641790996) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 8560117989505461846028) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 828743699055116308) (lf 4630585349)) (node (lf 3154468875) (lf 918826693429919772) (lf 3154468875) (lf 3154468875)) (node (lf 1062962225558880396) (lf 1135006070466002996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091597) (lf 1071947981182058534) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887797121270128132100) (lf 131954482839580) (lf 882795692287361060) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 864783498035593246) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 9372081019704308629600) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 1071965573368102982) (lf 7986798679) (lf 7986798679))) (node (node (lf 253975) (lf 783720904101576748) (lf 972885277557784644) (lf 253975)) (node (lf 1548443) (lf 1135001675372658732) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 972862741059141644) (lf 8523603999) (lf 8523603999)) (node (lf 3318163) (lf 972852292208951304) (lf 3318163) (lf 3318163))) (node (node (lf 1302685) (lf 1144021520621748288) (lf 1302685) (lf 1302685)) (node (lf 680003) (lf 9371864818334892130348) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1044920335634071572) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 9076861010750892507148) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221798021) (lf 3309941) (lf 9076861015148939018260) (lf 13221798021)) (node (lf 33538124849165) (lf 9371720694350722990108) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513262256791076940) (lf 9298077853035035983936) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 13503516619794991923246) (lf 138003205521456) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1171471) (lf 878300893987373086) (lf 9076861023945032040484) (lf 1171471)) (node (lf 99517816152213) (lf 9371720695450234617886) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 1130484879457419272) (lf 778323) (lf 778323)) (node (lf 16443449529) (lf 1044953871208480856) (lf 16443449529) (lf 16443449529))) (node (node (lf 3825393685) (lf 810743594935025710) (lf 1071975465952673872) (lf 3825393685)) (node (lf 4362575901) (lf 105564391194688) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 738668406630473742) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 8781289767206029213708) (lf 3244303) (lf 3244303))) (node (node (lf 1466531) (lf 16106766403) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 810743595673223214) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 882790749182656534) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 738668409583337486) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 8707691947592964833302) (lf 13355786375)) (node (lf 26941189349391) (lf 9297969746852769595420) (lf 26941189349391) (lf 26941189349391)) (node (lf 7852466197) (lf 9372081002112122585152) (lf 7852466197) (lf 7852466197)) (node (lf 132507124990184) (lf 138001057972280) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171597) (lf 131954482855966) (lf 882806686598234160) (lf 1171597)) (node (lf 7986421811) (lf 7527136360068471586846) (lf 7986421811) (lf 7986421811)) (node (lf 1728667) (lf 972862740790706184) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 1099008061853302892) (lf 2072701) (lf 2072701))) (node (node (lf 253979) (lf 878307492533633076) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 1135024765116842070) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 1130531059349127182) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 7231871351402665394188) (lf 3490079) (lf 3490079))) (node (node (lf 125905692565637) (lf 131956429054048) (lf 125905692565637) (lf 125905692565637)) (node (lf 127556637982856) (lf 9298077843139431333934) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145189) (lf 747687708499165220) (lf 16175145189) (lf 16175145189)) (node (lf 3178833) (lf 882783597659455502) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 9002686729286012026900) (lf 1335431)) (node (lf 128105521160359) (lf 7084261378811794538524) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 8265006135112823734324) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 882796796832153638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 918820090991370268) (lf 90165322580004) (lf 9597722763)) (node (lf 1071952929991475342) (lf 1080981568782778396) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215052822) (lf 1144037459110920270) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662517) (lf 1130534361507938372) (lf 16443662517) (lf 16443662517))) (node (node (lf 3557007381) (lf 13087604814) (lf 8781532985775163473976) (lf 3557007381)) (node (lf 12953526441) (lf 1080987066475216926) (lf 12953526441) (lf 12953526441)) (node (lf 16980353181) (lf 747682759690207244) (lf 16980353181) (lf 16980353181)) (node (lf 8523849793) (lf 7969669054559328321544) (lf 8523849793) (lf 8523849793))) (node (node (lf 34636696838159) (lf 963875879145463872) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 9371756731943835041836) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 1130504671472320532) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 8781532961585907662860) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 828743700665794580) (lf 2483200005)) (node (lf 15772000427) (lf 131952670900252) (lf 15772000427) (lf 15772000427)) (node (lf 44535523139655) (lf 9298122882434240004148) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590573) (lf 1107976778201088038) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049483) (lf 1144003926019784732) (lf 7969885242734605287460) (lf 95118293049483)) (node (lf 64324987412517) (lf 1008898686111711262) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288983) (lf 137998641618964) (lf 6510288983) (lf 6510288983)) (node (lf 17114783975) (lf 1107994370387132486) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563219) (lf 918828892922937388) (lf 8781623064364780814404) (lf 2080563219)) (node (lf 1564827) (lf 963865989043896366) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 1062934733606715404) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 9076861008551869251592) (lf 3482023) (lf 3482023))) (node (node (lf 1843359) (lf 963882483530252364) (lf 1843359) (lf 1843359)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1130533258775068692) (lf 7986864231) (lf 7986864231)) (node (lf 3440955) (lf 666610815545278478) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 738672807629848598) (lf 1543577607)) (node (lf 90673421238057828838834188) (lf 783712102304301084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 131954280874048) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 138004547862576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961448981879698046982) (lf 878307491057238046) (lf 828753596270444582) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 8264925058224903012382) (lf 101716973625493) (lf 101716973625493)) (node (lf 614427) (lf 747682759421771784) (lf 614427) (lf 614427)) (node (lf 135256306548920) (lf 1071975468972752984) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 5973155863) (lf 918829992434565166) (lf 1108015258624950352) (lf 5973155863)) (node (lf 8389107765) (lf 1135012670488936512) (lf 8389107765) (lf 8389107765)) (node (lf 827427) (lf 1130494775464869902) (lf 827427) (lf 827427)) (node (lf 3490073) (lf 666609713886167052) (lf 3490073) (lf 3490073))) (node (node (lf 10773348927599370608674) (lf 139646433083459) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14564253893) (lf 9297969756748374245422) (lf 14564253893) (lf 14564253893)) (node (lf 9076870068535266164902) (lf 82468741013526) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 9002749776382260445198) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3342721) (lf 882787995705966614) (lf 11208417415)) (node (lf 61026184060943) (lf 7896071240443822080028) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544200349672228290580) (lf 8265105227498765598796) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16175169768) (lf 1062950677531951160) (lf 16175169768) (lf 16175169768))) (node (node (lf 1204243) (lf 1135014319085289502) (lf 1044942872669356080) (lf 1204243)) (node (lf 3422871575) (lf 1080969474288910366) (lf 3422871575) (lf 3422871575)) (node (lf 1810525) (lf 1062934733338279944) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 1108015258960576620) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269899) (lf 98961281540148) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 1144037461929738336) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1130534357884059662) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 8707610877302113878028) (lf 3227941) (lf 3227941))) (node (node (lf 8412526037914533249156) (lf 1135030259721961539) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 131953072914478) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 882795697320525860) (lf 16175145129) (lf 16175145129)) (node (lf 3375445) (lf 8781532962685419290638) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 1098956382189256718) (lf 548869)) (node (lf 127005338443943) (lf 138554572824700) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053954476615417994) (lf 9298122879135705120814) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 109412288176133265261412394) (lf 90168208523300) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 145136138895364) (lf 107213659275292) (lf 9076861016248450646038) (lf 145136138895364)) (node (lf 91276186993368266130636814) (lf 7896125283639350624284) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 9298167931624653324364) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 1107986673805738040) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 107213927809068) (lf 1071965570347876400) (lf 12013723795)) (node (lf 11437512784544570687510) (lf 1080976071358775326) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 761933) (lf 1130537656016338952) (lf 761933) (lf 761933)) (node (lf 9335178535360133824700) (lf 1130538762373087342) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020038606868) (lf 131953476263988) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516143) (lf 7527055302971760164908) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 1130485979774369812) (lf 1597603) (lf 1597603)) (node (lf 3227943) (lf 76971183046668) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3490145) (lf 7305649324896429572116) (lf 1335443)) (node (lf 828755251310133384) (lf 1080950782456741916) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 112713566560397) (lf 8265060178308352278580) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 137999850012710) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 24740957888523) (lf 963859940924637212) (lf 1098968476816900132) (lf 24740957888523)) (node (lf 1369129474381430828) (lf 9371954881531346681884) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 118211661586583) (lf 9298167937122211463254) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 138001997496390) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966516703378) (lf 16107503779) (lf 8781695115361749106744) (lf 98966516703378)) (node (lf 516147) (lf 9372080983420424912926) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 1130504670935449612) (lf 8523620447) (lf 8523620447)) (node (lf 211114689036352) (lf 828737103596027912) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 86441664369572064459407374) (lf 131954280783936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568176) (lf 1080969475228434476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 891797948303196180) (lf 16443613413) (lf 16443613413)) (node (lf 3391797) (lf 972854491232206860) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 7305793440084505690132) (lf 11074084997)) (node (lf 26941055131685) (lf 7084324429206577840156) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435743043599) (lf 1135039059573309492) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855504637150434525356) (lf 107762541953072) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11611119757) (lf 774708756708950046) (lf 1062939679261327396) (lf 11611119757)) (node (lf 93089501971846011145191444) (lf 7084324430306089467934) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272279) (lf 138005084799003) (lf 15101272279) (lf 15101272279)) (node (lf 16577896665) (lf 129752774836304) (lf 16577896665) (lf 16577896665))) (node (node (lf 86871553228934) (lf 1008900885470511148) (lf 1044943972181082182) (lf 86871553228934)) (node (lf 1400987) (lf 918833291304992820) (lf 1400987) (lf 1400987)) (node (lf 6510338129) (lf 1130537656284774412) (lf 6510338129) (lf 6510338129)) (node (lf 3227913) (lf 639588116121894924) (lf 3227913) (lf 3227913))) (node (node (lf 1843393) (lf 1135019264605519939) (lf 1843393) (lf 1843393)) (node (lf 13758931077) (lf 9298167914032467279916) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 738675561106538518) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 7231799294908138962958) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 891795194289455126) (lf 4764852231)) (node (lf 846771849111306380) (lf 9371729701549977747484) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1089988771729391762) (lf 9298122889031309770816) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9372026984762366017710) (lf 135250333057072) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745222795) (lf 963859941058854942) (lf 9002893904764476096550) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 7527082316872943042590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 1130504670667014152) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 1071984265065775208) (lf 1024123) (lf 1024123))) (node (node (lf 1261038683465875464) (lf 1008901980485607470) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559221) (lf 1144026466813460556) (lf 12953559221) (lf 12953559221)) (node (lf 942147) (lf 1130511268139532302) (lf 942147) (lf 942147)) (node (lf 3473693) (lf 6125057699778824273932) (lf 3473693) (lf 3473693))) (node (node (lf 95119098552453) (lf 131955758227542) (lf 95119098552453) (lf 95119098552453)) (node (lf 15637995657) (lf 8265006131814288850990) (lf 15637995657) (lf 15637995657)) (node (lf 197919140266084) (lf 1130531059885998102) (lf 197919140266084) (lf 197919140266084)) (node (lf 3342663) (lf 78070694674446) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 9076861011850404134926) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1144052854756982908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551710789) (lf 9371954891426951331886) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 1062939682415673380) (lf 16040943819) (lf 16040943819))) (node (node (lf 1122437) (lf 878297595318222876) (lf 747687703466000420) (lf 1122437)) (node (lf 131403384971431) (lf 9371864809538799108124) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254295) (lf 9372081008709192351820) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 138001863278660) (lf 2007157) (lf 2007157))) (node (node (lf 3556941843) (lf 107214464679988) (lf 134148203872304) (lf 3556941843)) (node (lf 4362543157) (lf 131951999172638) (lf 4362543157) (lf 4362543157)) (node (lf 6241755165) (lf 1130481581190922252) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388959) (lf 666607514862911496) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12684861589) (lf 1144013272338382900) (lf 12684861589) (lf 12684861589)) (node (lf 8523341871) (lf 9297942734051098345516) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 81367081902100) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 7231952416195958210572) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3195235) (lf 7231871355800711905300) (lf 872488965)) (node (lf 1044936279962452104) (lf 783718704608559132) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886822541) (lf 963869282075787316) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 1130531060959739942) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42334217805837) (lf 1008892084880957468) (lf 8560118002699601379364) (lf 42334217805837)) (node (lf 434227) (lf 774711505488019486) (lf 434227) (lf 434227)) (node (lf 9076798002144061571270) (lf 9372081014206750490710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896983) (lf 1130531063107223622) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237015) (lf 138551552704636) (lf 8560181070686570725444) (lf 1237015)) (node (lf 1564861) (lf 963864889532268588) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1130512367516958732) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 891787498379329544) (lf 3195139) (lf 3195139))) (node (node (lf 12819095695) (lf 1135014321366990912) (lf 12819095695) (lf 12819095695)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 972862741596012564) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 8560262104693537964044) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 972858889278717972) (lf 13221601413)) (node (lf 59926672416805) (lf 8264916049926136627228) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 7896125303430559924288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 10402529328) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552835717) (lf 783713201077731358) (lf 8560262117887677497380) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 8264916051025648255006) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761939) (lf 1130481580922486792) (lf 761939) (lf 761939)) (node (lf 16577667257) (lf 138005084799056) (lf 16577667257) (lf 16577667257))) (node (node (lf 117658348609670) (lf 1135001675037114412) (lf 8781623065464292442182) (lf 117658348609670)) (node (lf 1548349) (lf 1135006073419169844) (lf 1548349) (lf 1548349)) (node (lf 15101321433) (lf 698139315632504846) (lf 15101321433) (lf 15101321433)) (node (lf 3244301) (lf 639588118269378572) (lf 3244301) (lf 3244301))) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 12027736550504854511682) (lf 9372080991117006307372) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 137998776008726) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 6789140487533087719438) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 828744800177422358) (lf 9597689991)) (node (lf 1062952877763625100) (lf 7896017197248293535772) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7852417045) (lf 9371954901322555981888) (lf 7852417045) (lf 7852417045)) (node (lf 1144045712696983726) (lf 891813891691561016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911367) (lf 1008893184392585246) (lf 1044926379995037734) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 1080962877219045406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 1130512367248523272) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 1130538761970434152) (lf 2089211) (lf 2089211))) (node (node (lf 1261056277933621256) (lf 1144009973803499566) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12685058221) (lf 138549740404814) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 137998239399950) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 738667310071709708) (lf 3408159) (lf 3408159))) (node (node (lf 125905424130181) (lf 1144031964036055126) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638143113) (lf 918829986730311726) (lf 15638143113) (lf 15638143113)) (node (lf 16175145191) (lf 1130534358420930582) (lf 16175145191) (lf 16175145191)) (node (lf 3359055) (lf 828740402130911246) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 7231799298206673846292) (lf 1597573)) (node (lf 92919941079177) (lf 6346391615862070296604) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 7527136372163099492404) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 137999849750566) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 864776894858919964) (lf 828752495148138532) (lf 1006739467)) (node (lf 131404458745999) (lf 1134992876326469660) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038939215151174) (lf 1144031961552699470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 1062957274601717828) (lf 7852564533) (lf 7852564533))) (node (node (lf 237589) (lf 112163273637964) (lf 7305793459875714990136) (lf 237589)) (node (lf 106115288703145) (lf 1080981568916996126) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101304989) (lf 698140415009931276) (lf 15101304989) (lf 15101304989)) (node (lf 1148555359906676926) (lf 8707529810309797806088) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14832607389) (lf 105558351282211) (lf 14832607389) (lf 14832607389)) (node (lf 17114341567) (lf 8264952087519248678956) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 828743699054944276) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 8707691942095406694412) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 81369229557780) (lf 1409392645)) (node (lf 7181033515) (lf 92369446354972) (lf 7181033515) (lf 7181033515)) (node (lf 1062970472097464460) (lf 1144013269854961716) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 1130534359494672422) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537246859) (lf 1134996726765027356) (lf 7969876235535350530084) (lf 10537246859)) (node (lf 16308920467) (lf 918826693564137502) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 1144052859924365436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798732086116386390102) (lf 1130534361642156102) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5838725143) (lf 878297596391964716) (lf 1044942872669454404) (lf 5838725143)) (node (lf 2056381) (lf 1144008874627416108) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 1130522263121756172) (lf 15101321431) (lf 15101321431)) (node (lf 3326211) (lf 1098953083654373384) (lf 3326211) (lf 3326211))) (node (node (lf 12953313437) (lf 112161125417036) (lf 12953313437) (lf 12953313437)) (node (lf 1614019) (lf 131952938696748) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1130531059751780372) (lf 7986815079) (lf 7986815079)) (node (lf 3522871) (lf 666610813397794830) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7231862348606289805445) (lf 3211639) (lf 6125057705276382412822) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 6641611578635998052380) (lf 59926403915789) (lf 59926403915789)) (node (lf 184723389923404) (lf 9371864829330008408128) (lf 184723389923404) (lf 184723389923404)) (node (lf 140203907735787) (lf 127553751547952) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 25840603750411) (lf 864777994168983582) (lf 882796790993518630) (lf 25840603750411)) (node (lf 134702322573461) (lf 6641611579735509680158) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007711) (lf 698140414741495816) (lf 1007711) (lf 1007711)) (node (lf 15638143161) (lf 1130531064315183192) (lf 15638143161) (lf 15638143161))) (node (node (lf 5972877333) (lf 864786796906020910) (lf 1108004263508508752) (lf 5972877333)) (node (lf 8389140541) (lf 963875884648546368) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 738675560569667598) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 9076437672385918910476) (lf 3375385) (lf 3375385))) (node (node (lf 1351717) (lf 16107724878) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 7896017207143898185774) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 1130511268676403222) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 7969732108252646506510) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134610055) (lf 3178881) (lf 9002839852772854530070) (lf 10134610055)) (node (lf 34637904994343) (lf 9371756723147742019612) (lf 34637904994343) (lf 34637904994343)) (node (lf 6241689621) (lf 131955086180428) (lf 6241689621) (lf 6241689621)) (node (lf 132507124990184) (lf 972878684984377400) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1171593) (lf 1134993975837745182) (lf 101160438923312) (lf 1171593)) (node (lf 3825524759) (lf 864777995108745246) (lf 3825524759) (lf 3825524759)) (node (lf 2056395) (lf 1130522262853320712) (lf 2056395) (lf 2056395)) (node (lf 8389566573) (lf 1130537662727225452) (lf 8389566573) (lf 8389566573))) (node (node (lf 1286299) (lf 918833285130903604) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 1144031964371599446) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 1062934733740933134) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 7305658327697637818380) (lf 3522847) (lf 3522847))) (node (node (lf 6641602578041397330052) (lf 131956428505155) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044953874094915720) (lf 9371864819434403758126) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908965) (lf 90170355744804) (lf 1908965) (lf 1908965)) (node (lf 3211601) (lf 7969876223440722624526) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 9076473705580984451092) (lf 1597575)) (node (lf 128104447402121) (lf 7526983236581629083676) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 1080969475765305396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 1130511269750145062) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476770955) (lf 918841536836894748) (lf 972867685371478052) (lf 11476770955)) (node (lf 1071961176664260750) (lf 9298122869240100470812) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038389123694614) (lf 138554572243022) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664576181) (lf 1098986071620747332) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626131) (lf 117660831776854) (lf 891813886658396216) (lf 99516339626131)) (node (lf 105565532881064) (lf 9298167906335885885470) (lf 105565532881064) (lf 105565532881064)) (node (lf 1135030266232406172) (lf 1130494775330652172) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8523620417) (lf 738665108900970504) (lf 8523620417) (lf 8523620417))) (node (node (lf 10551816850382935736334) (lf 963877535526600768) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1144019871287591070) (lf 7527136367765052981292) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15906709733) (lf 882786895388696596) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 891789697402585100) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3457387) (lf 7969822183543728963604) (lf 4630683653)) (node (lf 11745452171) (lf 1134999475544096796) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784583) (lf 9371909858729212428340) (lf 52232238784583) (lf 52232238784583)) (node (lf 130307497500845) (lf 1130538757541249062) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 1144000075715338268) (lf 8560181053094384680996) (lf 112711552835723)) (node (lf 31339638464533) (lf 131952670916638) (lf 31339638464533) (lf 31339638464533)) (node (lf 729175) (lf 10402881584) (lf 729175) (lf 729175)) (node (lf 17114783959) (lf 1130538759688732742) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838659603) (lf 918841537910636588) (lf 8707908145663846449220) (lf 5838659603)) (node (lf 2056383) (lf 1008901985317683246) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 1130533258238197772) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 5460875833932270125068) (lf 3514795) (lf 3514795))) (node (node (lf 15101075615) (lf 1008918473160097859) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 1080981569856520236) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1071941933398343700) (lf 7449927751) (lf 7449927751)) (node (lf 3473723) (lf 8559955861018387841038) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 747680006884605974) (lf 2617319431)) (node (lf 130303739125925) (lf 7895990175650529263644) (lf 130303739125925) (lf 130303739125925)) (node (lf 712787) (lf 1135012667535769664) (lf 712787) (lf 712787)) (node (lf 140203907735727) (lf 130852286480432) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961593097067773902854) (lf 918821190502998046) (lf 7305793449980110340134) (lf 9961593097067773902854)) (node (lf 134702591025317) (lf 1080959578684112926) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608356753915930) (lf 1130494775062216712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1108019664322756792) (lf 1130534362850115672) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825377289) (lf 918841538044854318) (lf 9076861052532334362712) (lf 3825377289)) (node (lf 4094009373) (lf 1144019869743693888) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 85221681004558) (lf 843843) (lf 843843)) (node (lf 3522841) (lf 6789068428839538032652) (lf 3522841) (lf 3522841))) (node (node (lf 10773348923200854310916) (lf 139651063988302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15637995717) (lf 9371756733043346669614) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 85222218137622) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 9076536752677232869390) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 734173611149213724) (lf 891795194960723990) (lf 13355901063)) (node (lf 25841409253391) (lf 8265006121918684200988) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262711205908) (lf 1080981572004003916) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1990771) (lf 1130533261190987832) (lf 1990771) (lf 1990771))) (node (node (lf 1543675923) (lf 1144003926154002462) (lf 1062957271447273520) (lf 1543675923)) (node (lf 7986372647) (lf 9298023791147809767454) (lf 7986372647) (lf 7986372647)) (node (lf 794717) (lf 1130533257969762312) (lf 794717) (lf 794717)) (node (lf 1139548161054703836) (lf 1130538762238869612) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286173) (lf 963869287243235380) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 138554572603516) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1107970730014720014) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 8781397853597086302220) (lf 3309861) (lf 3309861))) (node (node (lf 8412526040113556504708) (lf 1144037461594194016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 1135002771931119662) (lf 5302231115) (lf 5302231115)) (node (lf 16175145129) (lf 891802896575283236) (lf 16175145129) (lf 16175145129)) (node (lf 3391829) (lf 891790796914212878) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p39140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aee2cf86090ce2191a95cc5bf089248c2397c37305cd084e1098f21218a0f9c397529f83a24682397c2131e42431439786d70da6430c86583ed253d1cbe85d92b90c0217c43ed908f01f23dbc07b909d0e5e3f5295cd05d07de430c0ae90aca56f0da413352b581c21d543f1472f8b8e01b40e683b104f2025c10192530f0a1e2c0cd88610f8e1cbc3f383d5090e49140a4902901fa00dc00652b381ee3f5290dd21b0f054ac61998298a55f181431052ad85c2049a955c5790af600aa216c42d084e13ea954c1a902954a9e33292a58d721622951c06124f54a86338929ca52b021c0b2815b02c200b492e90ad20ba40a40c682e1249520be430882f0ad11f6e0e882108e6b1cd43ed4213a18a4a54109529f88e242d2940c6090c8d084e8628213211e4a2486192810d9a49fa94ec6090cd14a2636586d7219a0be485651e38ce217243344213a18a173c10991e32159084e94985cf03a242ec0309289010e1d2440f87a104254a5e3388668a52b0f8c8619295215a1b4c8658471252d4a6e3b1876ea53309041a6529787be42d2912d2250fad4a561f1929382ca430a948c5cf23c54a3e432928d90461532109c21304e24274945c3a505514a2601a83e921694a1e0d48fd4a50b09e4101528384e203c2940d0bb21860184866927b0fbe217c3a1808706020584016925d20ba40a40c691fea4e31f949388202a4ff0594856527d831a012c8ff527b8762170c24583d4a4f3497c3c55277831a003c00d8124a4eb468c3f0527385c204a2938c81f0f1149be2768430a4db16342f3526b8ba21b0c934c57d0cdd499e00385e6a4cb179c931d231000f482c419400580fa423c03f90bb0b8e01dc7ea800300020014003827924a6080c0cd878b0f8e1f9c1ea8487029512de13d8202896b12d427584b6a4c31a0c2d68588a4bf1f1c41e85e2a4bb00cc0178f6ea4b7170c24a83d4813f012c010809f05a60d3292cc81f0e9100f60e5803ca4af09c433552558e2a19ba929c1cd04f2080c06e92518f0e1d5642c875485e3004c007814685db0bc419882eca34302048d048578ad21adc417886110ad493e1ab835106a62e6a0a7c14f0e421c7c5c1414f96f61c745be414b829e006c0a5524d839e01340fb524b8202048a3c8c8510f2149262dc85e6a48f16c40ff524582020522921c7c71079077e0e5803904ae077a920c101025148fe3048648a47b07442ec8212a4770e4c8da5239876e144c1e447c3865a1f4c3e15237860e21cc3d9c85d0f65214e430885285a70b4c091423b83a608ec015521780c2485a91ac01d0b1148ce2e3923187620f4a917c3b100da0f52916c335068e099a915c053024948a60e885d50b11489e33687428ef7021c3bd922590c21d12911c8370f3f21643cf52218bca487e101921d8cda20ca3fdc81f0ff5486e42f879aa433482c3fa521787620f4c90ac0870fbe217c3a1521384720a62908c8671003217440046898b121bc434484faa41f0ebc1e1520d87620f3a905c85f0fbd482627484f90865481e0e581dea40b0a6433446858de21a12901c3af0b220f0a342c68509f500f615f8593007a0782900c5910bcd47fe08081248e2f15041ce8716a3fb05d41c48135034547ee0ba838d01b606928fcc5fb0cf947de37786b90e2947d637783970e2d47ce24d91f18e761dc28f7cc6b19661c7465847058a321c12096c6ed0e061c1434185a70b11049e0938013025947b60e780470b5e0b7c11081fc8e630034398872ea3d7183c20351e780fe479a8f4c6ef0d721c54275868c8eb721743ad51e7877212b42eb83daa3cb0e6c38c51e383a2087410851e18b26077a329c70b0ca5477e2da85e8a3bb014c09451db90be20ca8ecc10102991c663778718a3af0edc0e78055005547562d4842b0791215611c82669097217c42547358e6a21528e9cd7d1af613ea8e8d1cd1069473e40f87daa39b21843bd51cb82060d328e4c1010f03014417281288e731ce43c040a382fa028a8dbc39307591db68db876c889b11348e3c73d0ee547163778716a387182433251c18dde084c2ea85d90e3146fe2ec8210a37b074410951bb820e051a8dcc101028d46de4378820a36b08e414f51b387720f6a8d8c3b9235f176c1ed51ad83a2176c10951ab8a2610ca423c7d90e9f21643a747ef90de1fba3d6c859108d1d063a087aca353216443c51a786e646963768704a34721843eb51a18bb60842005c00b0002165431083c3108e21643ec480990de20223f9c76310451cf639e87f28f1f21943c7480f9052203a39dc73b1019467e3ed881f0efd467628c8438a3370da48c051998c020fea8cbc7a910ba1d928cac31d2327180437047138dde1c4a8c8c5e7231f1f5c4308834a31b1824322518b8f522174433518984720a6a8c3c5770afa19922b6c56b0ada19928c2c73f10d1460e0e981d50699460611c826c905b0dfc416517f8f961d8e4328762a2fb07941b78266a2f70b2c3e587a790ca1e9a8bcc3bb077a13ea8bbc2af059545d622f849aa2e708e41b7834ca2e305cc2888186905b0abc183466d90be1e0a335c66b0aea19b23e8c7410fa11cb6396882d0ad11e5e42887968f2721bc3c9486390ca218a8b7c7c922db21bc3b6477590521dd2436c86f10d945ae1b782688e7f1cfc3b4516982e614141aa8186a2cf05d429483830345) (ReplayFast.packedGroup 6 0x7ee0e781fa8417074410543c9876e0f2230ac6f30c291c0e37687028e031bb438046ff8dda1bfa15cc1d5057107de0e781f6836705e40d947078dda1c1a3efc07d1e411f5e03e92908e2f1bbc38b4769810246b201fc06700da3f2a002c005217600fc03387d6879f16e41d89267079d001604f826f013e0f8485a83e52186423c2399029000a1da48564005800a479c17c90cc8faf46fc7ea478b8aae19523c1c21b253d0396072802a8ed30014080809f008a1f5a137c093253d09ae135833304dd001604f905d000a018c95940058ed24174847800500d200fc84e85bb039a46fc7ea827904061e2c3e3883d013e1e0c00247d788e249cc8654769807e074404f8769043646823c1d20107c242d23b4d0ad0ed2430c0ae905c8ed3027c1f2803e8d6f18243214559a4ea48c223bc5b924fe476c924403f800a42ec2dc8559007e001484e847720ba42ec0e685b907621ada2acc85f106617a223bc005217611dc861803f02ba0f4c18090ad0b1e433436490ca88ef427404f925d007e073400290bb0b721e0c92443d38b720ec4924883310be1f7c95e43c38ed20cb441487c0807f423c01f847707861f9440f883b10b60f4c04f821b000a42ec96e90cd2186122c2dc809f00e607442ac800487a70f0c3f2881f1076001485d85b907a51d4610d8073042307442ea821088ef40a485d90ad08ee430c0ae90c720b911de814925d013e01cc00290bb0b720ec4924883310be1f7c1ea848723b204ec82e403f813e423c03981d1000a42ec2dc803f04364b7486683c30fca207c41d885b08ee430c245855888ef00141e9d25d0bc10f0e04f92dd219a086c03981d1000a42ec2dc83b107aa496c243905d0422082c2ea9253219100fe04f90bb000a42b40aa816320ba430c92e803f07b61294138814b2492066c0d488331faa217c07c875125823dba01fd09d219a42b40b190c3000a42ec2dc83b1013e381c70183a507d617a485a8835106620dc2c8803f10c2217c42c87d70fbe21e41e183d507a611dc23683ff0a56137c3598815251e1c9a96ec07304363c82944c7c70f1549fe1d887df24fd4a1e0da91b8a18f040494387e5103e20ec00285b92402492496c926d23be42d42c590cb218e43241db860923ba1a749145287813e01cc00285b9076249fe1ea8487029949c613882a8a4bb027c00285912511487e0e691df04f6487a3c1c83310be1e0c1018279256548860e6827b2441382641d85e48d6f1e0c3ef820307aa09e42438e088ab308442ea90c90e1617842ac86b6a4a709c40a5819b01d63f5495c84490fc61d5407151e58a7a47928dfc0f7013d064e0c980d2a35f07442ec820c9e4307448df4e09a50e052a3ffc8650ffd38168bf83a68d0b0ec497444678d0a13ec0848466813f027c84e4749839a4ae4142927087b701f491e409f9e4200143a483db090e46bc85d809f25c64a7c84785bb02b6417403f8e0502c240a48dc819b03523f549298003010d381600285bb25b9027e93f8f210e920f6c24391af21760ee400285df1c12381411581d10102056c82e84ad219a46b42db827102c240a408091b9033606ac0d48fd500b64b94043802d24ba00ac0c6809f05b6492a972c0050e961d0c3e3885f107a1d4490080dd216a025494ac053005549fe790927f0e9146be00283b10b7201841ea87e50fbe207c42f883b0e864b6494a90ca87b70014790874925d64bb48d792e302b6417494f908f0b760f6c3c587c7107a058481481012402179c85a858f21960b848ee43db800a16ec1dc92e525ce0f6a8d7d2eb077200142ef91af04554bb69758f21215a056482e807f23ce43348d882f9211d46be04091aea5d700143a484bb0bbe0fe2974c48d07a94b9e2ed85d3211e432425bc1cd096d1d2686184c90e920ee48618f2125ce016402f91af211d4b9e1ee90b5000a4b462c892d10bd54b96002808100f6423c9708fd4a5c7017c97181d1211d203626f880d10ba205a971c05f2342423a970c5bb25094b7e03d91b2a5af164496ac5b50bc91d268618f21000a42ec96f86d521964b6441d881f0e924b5403083b10d9e433400286d521964b64419885f0fbe496c82e85b907aa121c41d881f0e921e0c08092d7029a423c03b92851fa94b7e79090ad02be3c8485d90ad02b2417403080050b7240a493e925d010e4b763a587c7107a17a296dd28f0ffd4b662c79248a5af00142db83b100c20f5492d848720ba01f40a6810125ab40a403092d38062021a968c03510764b3e40f8749010d4b3604091b0a5971d0c04352c9a31e492292fd25f0e95490e921874aa58f1d24152881f0f4121164308844a58b217c3a8484d90b22132961c2530b2a107495752c1812e037295fd21b05494a4e078827105494a2e0e6820304e2051c862c02101e11ee60d4814885f721bc3dc832c842709c49454005a18a084c002807f00ea417479082fb0dae4a4a17dc07f00ea3c84856815920b9001610990c505f60014038807320ba423c366830121994a261f590b4800b431410982fb21763c84944908f0b8e1b34866830120ba427403b8fd500b24a143c1885f0e8600140435285839a4a1295ec13b07a94a26790807d20ba4a24949c15b21854a2636b82fba15a0bec038807320ba0bdc84742fba15a3c8494982fb00fa4a2484742fba15a417436582fb2199)) (q (ReplayFast.packedGroup 6 0x110c3aa403f85620f9425d803f0df200142f58835234642747b642b1806e01cc002886f087e42fc85e82b10ea24082158c037213600143a890c104fa0ac4071486f806e01cc002886f204217548d990bf2156426c2f588370f3e024c109820e90df001421f90bf217a17ac41b87f908b2024c43750918482162282bc5a70dc5409e8c785eaa04346c48f04fdd906a17827e5d25b24613d9e13e86548eab494486747538b721644932443f806e01cc8d842b18b6a1fd43fc884b106e19542ab85e0807f00fc85f83ef217900fe1f283e7219d00de01b8fcb000a1d4c7e985c7007e3f5c06fc3ef07d63f6406f8fd0807f00dc7e580050ea63f4c01f8fcd05623f642a583ed1fa203e47a1841708b61fd4905847124f63f743628fde85631d5421e844110ca10fc2a585c7039a17a441a8833106e19b490591a9040649ec138827304ee3f7c158926b1f9e1c241d287268eab152c856475387ce0f847ec8fd10b76037e90088352346427407c8f42806f00143a9844300ce00dc06f909107de0fac84985b924621f8c3fc80f92196115a06fc753000a00dc06f9057091a110c033875507a1037e03880f901be0fb47b1909281bf3d9c845803b01be066c922847320413d8e03384430b7248c43aac7e30ff2038e2a58458806f1d4c03380051faa00dc13c84430fc61d5407181350ea6019c0028fd5006e09e422187e30eaa038404b90271ec5156607c8f68806f1d4c00280370ab20fbc84f83ed21324254859c4710da6429a84ad05902ba425a2acc753000a20642ac508d81f23dc22acc753000a019c221908d213e0fac07c8558a11b1d4c00290a1079612ec1f880491faa482c41985c7088649b485185a90a964a2482dc409079100de7ea87e1039a019c22183b100e203e48668f690336025c9228149204603f401b5027a522038a3a9c0050ea642341f3807507c2425484980f92116432c7b3845723f64272423c595012e00ec12980b5108e483a7b6c0f91ed91d4e002808b0ea64a3c1f690b3075e0fbc85e909b04f201940e680f91eda025c01d8417204e416c2a5845b0fee1fd439892c5027a0372813d1d908e6409a3a9c3e707c203e403a92bd24ea09e4032925d21723dc404b803b082e03843a991a3241e155443052bda14242647b485bb21424326864909ca573066c959c54303914a460cd814aa51f426c93a90bea16f105490146f9a16e0f9437c50b7a17a0f8485b52899c06486422a527f85760c7a7edc5150dfd35662e991b29aab1f143b0486f89822da240cc06510dd1be61f590b2891321e486142b187aa3f6c1d88d551ab249ec2448fdf24d61b243848fdd0b1e152c39186f70df61be43e0832d10320ac44175275a3d6430a939c18d024d425622291b30ba64252930c83b0bd5497622291b30ba6434292dd21908ad156685090990ab23da2929c58f0bcd427601d909c9ec703e47b151eb8cda47aa430c27910c149462dc9247a462001e00385eaa46705045fc522189d6154a90fc555241d487601d85b9213a49d41ea4559807642742dc8558a3f71fe43ec51eb906617ae2f585550bd1478622284432181476e2a081b2a3ab14e42a951c1880a028a700cdff1c0213ea8dfc7330f1146b620b920e81bf019c2218f672116432c04b80df0ea61d548d187e32343483c2aa9230a19b019c7ea87e30eaa037c071809704f23da2865cf67082e422a864d18f240121e690e9200884f02842138878a15b42b470150c78b7248c2861c06525c142ee2dd8202a16b16e491890ada432116284ec4172405423e37186830dc1417618686da90b3216470150298b1e17aa01bc0370e6121ee05b802a90df3f542e3827910b1219622184411fb5218607092510405217e142885d888a2ff242cc7e72512080a428c5d5041d119e8bc8466909f16ec91048438b76487a420c5bb0bd11d262df8748907f07448e0483180fa4762416c05b25c120a602f9284904f0edc930481f8762496a169c10305a520760e591e0830f05cc0c3419f82ea067a0d2c17503491bf637386fc83bb072c0ee41e38396078a0edc1cb03b507860e581e0831305cc0c4418b82e6062a0c1c173030506160b981848fa70c3c41641a782ea069a0d1c175034506860ba81a087ab0ec41ea4203839a080a386c6e90e190f461d883d08f6f1f4c3db47778fa61dda3b5c7d30ed51d7e3e9875e8f8320a43e048059052209a3e3c82910091d76414875c8e6f1f1c39b47a38f8e1e8a3a5c7c70e951cce40f87328fcb207c3f2481790a2205a3f6c8510fd91ea642e87a88f7f21943df472b90ca1caa3f5c8650fd51f1643787c48f5f21bc3d7481b909e21ea1b2c85906c91fe642c87f88e9b21843a6400d90be0032303c8430c0d20664208606902f20fc3034569906215a226fc81d09bd205640b84de9027206426f47c59026137a3e0c81b09bd1efe40a84de86cb1f141b2432d8f820cb23dec7bd06591eee3df832c8e571eec196400d8e560032399c73300191cde39b800c9fab171c036844324613dbe03392b89c0f073c92341df8b2e077a701c06d246521e61dd91ea8e0b1bb4382485b8a6647ea41ec3b723a9042e0bd810a8d1b1bc4346424383a6090a388c6ef0e211c563778714841f0744107420d83a20832203c3bb080d06660bb819883ff073c0ff41fd839e07f20fcc1cf03f1) (q (ReplayFast.packedGroup 6 0x4b4488a52e1894646ca968d0cd21e63f3c79e8031201e016c96090c2a31f3f3c79e8161231d4b069678788a19b3f3c79e92d122c2433489487d7210e4b849689161219a44a497f92c121a94bfe02892bca5834b448b090cd22524b047e78f3d201e016c3bd92d122c2433489486d322ca166c9609273a22a42f40f08fb5057649ca866cfcf1e7a4bfc7e78f3d222a433486a803325a24584807805b25121d148e6816502be457c82a83e9228649f42ce90bd1f69433696891610432433498acfcf25fe3cf21e8c44307a14b8e10c81fc8d0f1a1c15c52d1a5a2038c2ea931125c54c360af9128a5c73f3c79e930d25c54c4e0a99086a61b4b4407185d5261a4c4603e87daa61b4b447e78f3d201e016c843930d26224c4c0168033006a43547ec9142a6273f3c79e900f00b64454843930d2622021c3a291cd2626435498192731f694c4e7e78f3d201e016c9689087261a4c4407185d500a207dc093812906ea006c107818d23014c468b2858f05764c543a291cd2626078498853139f9e4c4c79e53159f9e3cf4043931380664c4686590d4a61b421c7e78f3d261a0b840ac9128a61b403c88a92d1261e4354988930d02514c467e78f3d00963ed4981877f24b24bba987c0510b5e0b940fe530da5a2038c2ea801b0fb54bb60ad915ea5a33f3c79e900f00b64bb49689142a60f202c24b52eda60e45447e78f3d201e016c1ee92eca60f403c986930722854c362dc8fcf1e7a403c02d930b806a4c26043925910764802976d2ed22bd4c1e7e78f3d00b64bdc86a85b9260210248ae84431f954bb693092eca60b12ac8d952ed9f9e3cf4043803302ca4bb486a53038b2642f2980c5b100aa0f2297fc159210d4bf6122858b03f54bee0439261a4b2498297cc79f05494bde2dc80330b26497a97ac24306994bc62c985b5212b425485e52ef805e458e02d808681c74bbc0714f67842a4a7a071d2f1210e3d9c7da916301c645842da8fcf1e7a4bd402c805b00c2403c8a8915d2192450c1ee915f03523f3c79e81612372415297acfcf1e7a3d9c7da92f3805e021a978cfcf1e7a3d9c7da802f00ba021c977d2591076458c07191df22c14a3e01785b524bf497c04352658812483a7b3d2651f9e3cf407a900f00b6021c07a900f22c6038c8b085b50e864964425883b222a17942ab928f1ecd488e7e78f3d02a6488a976c21522514bae14290baa4cb00b47e78f3d0066435401a914300624154932915107ba457c0ad8165210e44a4974c18d02024b9e16e8122a5230b941e480cb03fd49968b180e322c216d47e78f3d00c24a4491892170fc600b401980350ff243548a185b122ba416c22b50d18b6a110493240e3a2c643448a8911501c643cc42c915c81c7458c86891510b7e3f3c79e80e300f23db486a8033242e4a46220915ca1a33f3c79e929100ba017c84390d121e54b962cd90bca5233f3c79e9291006a4b261ef9142a52344548b180e322ba01ec7e78f3d010e1d143a191a30cda12dc87992c925223ed2964c3df228646b486a8f6d84323db225bc5c1096d4a4607a80e3a22a458c7e78f3d201e038c89492c90cda482c94890f3043a3dbc94f9150a5c7421c970c15320a94b26071912925823f3c79e805b25954b067e78f3d005a00cc01890d520aa4af611185a5219f0b740fe40e39f9e3cf4071803522860fa486752b587be4542071cfcf1e7a458c02d92890e86482c7b780e322a14a462e0882881c73f3c79e805b25124a443a387f907c64574071915ea523458c947c44522b94a267e780871e79497620492518b3a483a8d6c59d235946462df802f2321491e2018614a48b11e48b252278fba1d2c04352238352421a8f0c087244e080a8d0c5bf2323110490b518f8dae457a868cfcf1e7a1f5c1f19129219f05948af50cd80fa3db2865cfcf1e7a05640a9912905ba4152860c5db041d3f3e07c915d1f6a3f3c1f283eb07de45448a1886522c142fe8c8920ea17b00e41269206a173200440a50ab8b5e07f27e7d0ab01263f3c94f90f2a16b0a947e9d2230bd53f3e85583e1216a45847e98fcea16b0f9c85550ad8b4a07ea855d15d22a242ac049808b222a0fc47b690f3103203dc80750ab87da45848ae85b901ee403c0338443248d42568e68fdc9fbf110c85a4fd387c20f9c8a191611fa645727ecc5b103f93f5e2d881fa9fa716ec07990c91f693f3e8a1900f222a12262dd848888771ec41834435886a139421d48598b8e01b413d844110b13f0631c867690cb1644964909c90a30a543a8c5d52379039608080e5248910fe14a885081bf01ac342403f8d36162201bc03f006e001421f8fd301be3f040358fd91fae3f3c96e8fdf103e1f8c3fc875110ca038a846c19b03913f3e01f80df1f823f647eb815d1f9d3f6601f83eb1fa20fbc7ec800501f23d0c810d02721393dc641a85ea81bf00dc03980931eda00fc01b80930fbe3f7c21f8fd3000a037c7eb848b00e60844432867b1925037e3ef8fdf0b86037a01fc037007e087c0398f6d8b9e1f6a158c0e1258a1fd422b403f800a00fc15883eb10de42e40338443211a3d8e01d841708ae1fdc3fa91a324164682437c06708864942158c03f000a110c01b80730562428404980f91ee2025c3aa821121a11d560338f6f04fa4ad237cc10123b90ac601f82b11ec60012158c067000a) (ReplayFast.packedGroup 6 0x4d2629c9347873647129a2c69505954d0e232810aa6830db48d2533f89c612ca99ec07904154cee2d581faa673091c163533780fa46e28aec68b22b91e663cc8288a66b16ac0fc53338e561ec418147998eea1e62998c5af0b561c1a26dc2cb0f4a1eac17d87c709b611fa997c61d0a1a1bf2996c37923494c9e3c787a7264d0b26195824705914cae2fe822ea6530ffc210532784b60cac16553258d461c0a940c5a72501189e31986270b114c561bb93148173030c05c802aa64713b421b5321877e10ca98fc23901e14c761bb85150e054c6e1ff841ea62f1ecc3b853158a2a4af2106c5d504194c4e03c829ea61b03a414c52ed8ed6201a0d3c53301b6069a974c1e505d14b261ff844ea57b18dc8d252b58c72032c1365291a38e113a945c115030d462e8c582caa5130d0413447c18f8221d2939c80108f5491615782faa4470d6428380af023a062a8b2c0eb053d45868798166a2bf1fb43b3480f901e21d28a8c5af03f1450e20384faa2530efc20f50f38ec61d6286ac267047a190a843c05103ed41562d281f89f9f2edc63b80af15293ed606d8b409e7b167485e4eff8b4a3be602381fa8bd304048eb44138b8e080a141c77b217906c624390cc81c7038c30081b081c73f3c79e80e321aa0a0c02f806121e645447b3841322510a0e8b08fcf1e7a0a0c82a803124c24a22141cfcf1e7a17a48a882831f6a00bc97d91608507038c86a8051050601ec1dc81cf1f9e3cf404e802b0202421c77c914307ba4bb277cc0e321aa01440e783b9050601ec04e802b0202421c7e78f3d006a3be492c883b1dfd457608182b89dff17ac8b045e9a2c216e47e78f3d0bd200b401a9143006241540178fb522ba3bfc1ea515da2c216e43f2883b01c643542d8916124a64a448b2511580f22142866c1a9218b01dc86281508bd34a2492c883b22c216e42f44eff890e433409d90870506052c8ec8efea19b0a0c03b813b210d432e2c980330e8a1d0c8e6866d103a078485d835904660f4a77fd22320a93bf6019877b2605038e7e78f3d01c6454403092f722c13be67e78f3d0f77017404340e381c60a0c03d8fcf03ae06c4428822a88270a0c03d80e30ba646cc7e78f3d02ca05648af84a3210d0f4e02f83d3217506c60d8911487a70abc1c382890f2e1eea0d8cfcf1e7a038c141843f21e6017c0d890d50066021c3a291cd08260f4c7da90bd2606167496491608f1b16ec308c5930bc911de1ce85410e29104e23b91510c22038c141843f21e6171c7e78f3d03624354019805f1df23bf490b80870e8a1d0c8d191cd0cda482c90381e104060f541ac82af070e08cc295832d25ee45841f4915d228610f4907841308be1f0223bd15101c60a0c21f90f30b8e3f3c79e81b121aa00cc02f847722bd18460d890d50b2645842ce914307d2457c0718283087e43cc2e38fcf1e7a00cc02f8477810e1d0c90583d50d0a121c84392a905050f4e07a8282852f14e438a41b1a19a038c0d891510ba646cc264829720aa4c3c8b28fcf1e7a01448af8471228616c40fe82dd02ca44a214bd0cd0362454407185d323663f3c79e816122be128c98941b1a19a0a0c1e991610b4a11dc82a878d03620a5c16f82d922ca18440fd847922860edc8eb823b013a09b2308c05524e50a5e3c6847720aa0f4c8b085a503fa01548a186d3248906c63c68fcf1e7a11dc82a83d322c2169407185c9050643340e78eff1df6004c0fe82d105be0b6498980290042042434685890c220d3414b81b101e11e367e78f3d08ee4c3482a447787a645848668051257a1e3423b828287a743347e78f3d05060f4c894878d02be415423bc1a923710f4e0718283087e43cc2e390cd1f9e3cf402f83d321960b74843905524464a2c7e78f3d0062038c141843f21e6017c96043d385063f3c79e83d3210e11dc82a922302c2457c95a86d522c94ad684392b505e207f295ac5b124e711e48a14477a19a3f3c79e80e3050610fc879805f00a204040fe858b08ed0f4e7e78f3d01c60a0c21f90f300be054c82a805107a543367e78f3d01c60a0c21f90f300be003c03d807722a2421c866916121960f4e0fe858b07a5463e39e8812a19b0a0c03b9087001e169486581fc887f01e421f500f8f4a0b2a141cfcf1e7a403c02d8283228600d404387430cda43348799317256a3f3c79e900f00b60a0c8a18035010e1d148e6918f219a43cc2aa85bb22c24bfc93990d4a56b3f3c79e900f00b60a0c8a18035010e1d148d1918f0f1a4ad42aa920f24fa3ed420b915ca56b3f3c79e900f00b60a0c8a18035010e1d0c33690cd262e43ca92dc5bb24011e3698a9128850743348798fcf1e7a403c02d8ef91dfa4c6c95a915f07d2458492d90d50066021c2c9803300b61d143a191cd0cda20740f0882d21760abc1ac827f05060bec3c6825aa4b7433487992b522be403c98083dd081245448ae8fd50886496a95ad2b526363ed48c780531f9e3cf4807805b010e056c0b28033210e44a497490d4a56b43348798fcf1e7a403c3a1866d256a45844169114a56b1d0c90590cd21e6403c8ae8fd525694c6e86690f31f9e3cf4807931b22c216ec97787430cda20a488a531ba01e3f3c79e802f219a43cc1ef91510b8e457498cc443242d463e7e78f3d20aa463c9865317a50a4452968c2bf03b5463e82a918f22c2)))) (q (q (ReplayFast.packedGroup 6 0x13a427c8285009210e419a834704da213406b86052706232c2cb81df24371df43d6938b0c412e1e13e82a4919701246fe88c7883a023459540d7a70638446a0802d09f213a40ef877d0e9e10dc765841909f213c427484f502fa05e45c38ac9016a035c07891d291131074907484d850a0cd41a3826d09f205ec0bb84e902fa475c0288439109a3a6c6a08dbf083a094c5248b2b03d604545c9484d89d213e40be817b23ae10e41428047066a0d1c1368605111221340be817904a6231c20e8b87119603c49d148cb970e13c419e820f0bb21c645da864f1759231e1298ce9118e387410785db0b9e3a2474980610b1a4a3a463c27b16512226028804702fa05ec8eb802d1112094c4638ce91b42232c70e85c184f6170402f82a52436080a465c17d02f6475c10a815f1cd5231e20e859510934b0c424888fa39e483a444c605008e2136664884d27023472426c17d02f209ec2e0805f04061e1c426865501e234342228d30850b0cd41a3826d09f205ec19e84e902fa231c14281cf03ae475c49f938f005610e4444888f04a64e246a08d1d270e0a6c13d8d390bfe25a2447c3b909d213e421c834702ee0cf469e8ef11d2e3ac4465829b1c6209ec4af80af111d232e2df803b042e086467e8ee300c24c22444c335068e09b4142817d02f613a427c91d7087224f44448d3d1d2e105c7634889866a0d1c13684e909f205f40bd828523ae10e40e7802b271e075c463833d27120a6c4654285918e0cd41a3826d02f60cf40be828526f24e0c49e93a50536074401583b727164e0c0bb88891a7a383c0559390a74b4e0c0bd817d270a4e944658ef11c1e09ec01c8e3103a24e4401548cba70a05f40bc80f102f605f49d181d100560edc46553a5a70a05f40bc8d4104fa03c46865383a74a4e0c69e5379850a231c19a834704da13e40bd833d09d205f421c83b70056074414d893727464e149d293791a794e9612682531c1d4e8e9d1827d04f238d29d1c4f909e213a427a8d5b04f6474a49bc17d02f203c2142c8c7066a0d1c13684f902f60cf4274817d02f2396c6908e5f1bee4e8c12b8439076e00ac0e8829b1c2a4e1414280f11abd231e19a834704da13e40bd84e902fa05e449b8e5b1a424e3c6fb8257274610e41db802b03a2231c70a89052732077c72587790b8e01b4336820304e203c44a080db1abd4e8e6fb8257127a1064727538f9a42396c19a834704da05ec0be81cf23ae24fc0158e47077210742ca803b1c96483c04987dd19c21d2c9c753a19c3a09e46b253799a3a343468d8279049e4e1249fc17b02fa4de249bc937066a0d1c13684f902f613a40be893f049e094c68d81cf23ae00ac21c83b90ae207ec9c589c3273f024c2ff83f4a73b00d49cdc17d02f203c413891e0a6f307ec0e78571005524fe19a834704da24dc9bc84e909f210e49c5893d82f605f449e893f00554e2e9c58419082a34a29c5cd31083a3a32465c179128624fc46580db1aca10746865379866a0d1c136938b02f605f41db802b26f2241249bc335068e09b49c5817b02fa34f449b802b039e383c1268905066a0d1c13693798b0215ec2c2817b02fa024c9bc894aa7330f841ef822aa727024c1154937866a0d1c136938b1c6234f4325817d02f20edc1dc8e971d6200ec2e3806d126e383c126859d240e4e4c3bc49379c620ee4758806d0b8e0edc74b803b0ae205f40bc81fb126e3b8c1128cfd010e1d0c9c9c66d250a080c9418d76926f38c41dc8eb100da171c1db8e970076330c1a3817102ee0cf42c89393239e1f94907909d24620f54283841108be14ac3df87f1089e035413c8299111e02bc49b53938b8e38229c5c17b02fa074401583b7077215c49c58d3d1d2e3ac401d93931c1e07ec10b821919fa3b8c9cbc061272b16e49845393876e3a5c01d824d27234e4477183b71d2e1674126803b07723ac4483821f271a33f29c8c3b91d622074483877f0126496467e938f80c2021a9c5c4e909f20edc21c938909d213e41db8439049e24fc9c58d29082a34c29c5c3b727154e360308282a71315c41db938904a624fc9c5c41d08323a329c4c17b02ee346c0fd8215042e3494664815f024a34429c3cd411a7a163419a834704da34840bd833d02fa347414d827b270a093c68d81cf00560ee4696806d109d4e160bd817d126e24d40155383849e346a967c17d02f6475c69485b503a24e0401583b90ae234b40fd82170bca332441d803500c24b3a9c0c17d02f6475c694804700a2332468884791a8a16bc0af8d25042a07e29bfc137034107e616f81f8a6fb081410391b2a6f702bc0c453798bfe08ac0e7802b03de16229bbc6250c6216228afc4530a0202bc0c4915f26514dd61bc851d26b2469434d9364a6e71ecc3e6537183a6074414c536f8a0a4a2a9b6c143028a00aa9b5c5270dd205cc28287bea6d30b949aa5367876e0eec21853298a024ca29b2c62f0c46162234fc69f0d4e16229b1c5230a4e31a29b0c3fb07e617348d9535f8bde4d761eb83f0a6b7149c2948b00a423142434a86fd24224d5a9acc3790e054d5e22f84bf08fd4cb628e932c84b70d4c151825aa61b0ccc197820526194d562d781fe89b31364205847ca6a70e6c150c6bf0a7a1c5214ec2a106760a729a8c6bf0965096e119825aa69f18d4218534d88be1f129a5c65f268d) (ReplayFast.packedGroup 6 0x20cc41d91cd0cda496490381e104aa092c1f583dd19c2392c8c892ef07a524567278d212192391a447ce4f016a395c69083b70772391c72583f5213a1f643fc841701ee115c2218d5e816b348400584f902f613a40be80b5122a00ac1db83b91c8e392c7278433082e270472983ef19c201844e58671111e397a4e5ce530afe167c19a84e91396190a4e0c4bb1c9e13c427485530a962702778ce53076e391c36984711cc5272e3688702922b24547298335068e073c133858103a2002c2cf8d2109f213c419e84e91c9e0fa47238433082e191c3388e5f053647144ae89cb0c9e26da48acd21039e37dc01c8335068e099c2c081d10016167c48a85ff0c8e48249cc83ed1c96338403091d1259524567788ce11a42073c19a834704ce13e40bb84e9120a221405783ed086624528e8c1d11c2a01b42e3817b02f2482c06f83d51b9a121c0a84ef19a42073c6fb803903a2385419a834704ce05dc042805f120a2214057891501f648241ef938d1c95231e0bd817d2555223e2208f6288730a6c07841df8aea192205ac1df1ca602d47238d2108723384727888f005a05e40288df7235a1f743a5808702b6017c6e693371c29223e0b08d90887302d472381df1ca601142398d9083bf02d40058d21068e0cd40ef804500a2338413384391cbe0f8c72591911c9d10e62cf84f909d219c430482858866191a0efc0b51b22391c36888c6816b0fa4447400b850a002c72d8d210872391c02a8df704ae0124670802d03be1df43bf874f24b2393c20c80b50012021a447c04919c2014c7788d908873002c6908e5b050a10e412b888f1bed3bc60b08e52918f11e4731488f80a236440238ce102f2054c1788dcc887313a427c83bf0872002c6908e5b083a0a1419a834704da223c02888c7172607ac59548c7a5863642447c00b1a42396c142802d1bee10742ca81df108f223c3bf400b850a002c423808f19f9211e0058285108e3a5c69e802d118e383c02891d11dc64de49c093831de14e0649b8295270238c29c1c5b521923b1a9bcc00b050a211c74b802d1a7a231c707805123a23b8c6bb92ef0e8a468c84e8ec6a3a33a5c6dc84791dea1b446dc8e9708e63b62463cf3d0efe473c8d68ec6908f01240298cfd1b72054c6f4817905e1165e0bb859680170a14047800a8b2f045c5244099812e02d2005c2850016211c04c8cf504a60cd41a3826d09f213c4274843719e210642a9854b1761026619a834704da0a140058847005a13e4274808f086e33c407d8099118e33a42cb83e907ba33e467685b90bca47440ef409984a610640bc8ac902ee292465d817102fa165490787d90e9e1e7c04c80f0908f00b46648049008e011469493831a36211c9d28d38908f20743bf91cf216e34c2005c00b050a00b442393791a5a4e2469c858d27164e449d3d1cd1ee14e2e2e9802d02f605f48eb80511a2234a42c68d31216e468c41a85e502c216dc8d98d35094235229c4c84726f234b4142802d02f605f4698938923ae34a49c58595241e1f643fc845b07c6152c69a5389908e0214142802d2706346c2cb938927214de64238285005a4de469c8061010e1d148e693a71a36165c9c853a782f605f48eb8051274b34a4688847308f234d43688d44a7234e0c9038d1aa71f01840be817901e20a5468e938d8b8e4e6a9bcc0610b1a16e492f4847908e094c042828526f210649c58ec300aa001498193898efa1e7c9c3c2a504e224dc07d537989f213a421b8847066a0d1c1369378a703017c2dd939aa6f3094c984c67d17654b3e8eb83f4908f0a1401688470b2e4e340168597217a1df43a782530506002405a841927160f7c75248478c02211a961c177022a2922426d227241d211e1298335068e09b427c84e9108e10dc00284191655211e1298335068e09b427c817b09d205f48eb843927162caa236c17d02f20a5407842a7883a211a04cc50b01aa09c405a82a7175a02641c183550a6606943b787630f7e11b40c340d781ee0a7a005c34701ae09c4142833504da002c016884d2586332402480471a524e0c68d8595259d4b0e12982a50f3a21148e692c303be231e46380550092336a463cce9008e37f2426c4f909d235046808253009210e44638e9a8017035c1388285005a002c9c1884d0b2e4b3e90388cba5f21df2005c347067a035c14d8285066a09b427c817b09d205f48eb843900a205f40bd91d704e200b400588cb02fa05ec8eb80870e8e1e7c15282531a5234442ca847308f234d46a292cf0da234e2465c2711a823a6c129841d1656086485a8ee6801701740be817b23ae05e446581470015486e6d3815f1cdd002e3028d171baa094c20e800a919701846df8eb502be3d9c740484da706346c70882a50f3a21149618dfd00a63624310c17b02f2054c2e0c1471b8d035e1428335068e09b4426938301ae232c3108cdb243617046fa521b909a232c3108cdb050a00b48de85b30bb6173c6ff8e0d00c2163492f4621a4360cd41a3826d050a213406b86052706165c0ef877d0f5a188420c879f170e05f40bc80f11ad9486e4658335068e09b4142884d01ae4e0c0168d1b1992165c90387790cda486c68e805f096d486e68d8597005a481c8e6883525aa34e42e791bc91970cd41a3826d050a213406b93831196346c2cb80490c0a00b490d92069197)) (q (ReplayFast.packedGroup 6 0x33e49bc817d02f60ee40e8802b00a636d41ee91d0a6f3011402b8285249634e467c8ec31d2605f40bd83b903a200ac016919f1c1a01446da83fb2362128c0a98de4a55b07448d6524b850a492c10e929ea4970f8c19a833d075a13a4278855302ee05e40e4477d99a2087467292d10efa35163cf83a505550a166a2924b077205ec0be8285039e475c0158ce900a233441f1847319e90a16005924b255a19c4304859f09f20d1c19a84e904ce0f7c14252ad9a8a33749258045068e0cf414d8d0104f60f7c6788cc909f213a42198ce9082e2ce42ff8bf2a35b167c1a184f50c12162436986cd0d193516022924b0b9a002c2cf83b909f20d1c19a84e9235a347402f92ad08663c1469480870e8619b425b8d410c1219c4323864307c6099c69a81cf08e2162434d8d44a5e3014c6d551ad808a492c2e6800b0b3e0ee427c8347066a13a49568433235a182433886470c86099c0e7858925971a6c38151ad805e0ee40bd817d235a073c01580512596017c04387430cda12dc74d8dbf08e60f8c76e52cba35a05f40bd83b9039e00ac0288e299b1605841f18e28a35b00bc9658e251c3a37d48cfcf3d233e46b2965c02f00be021c3a28743239a19b425b8e111e7a3a6a956c3df2497015c022817b02fa34e467c8ec31c5a00bc02f924b1d26475c70680fb050615549cd524b80be00bc20b80870e8a1d0c8d1866d241e15544148203249635ca90ad2c1096d47460b08ed4a12b05ec0bb805125cd409e68e8e351c4237c46ad4f67853624da782c02f006a34a271cc59d050535fe02d92c1105135c6019802f1a35354e02893689a9319b44148d729383018490a92a288db164c84a4057808a352402b846d1a6a3d9c8e88d1b0b2600cc8139259107617942d985b71afe2702236c46d259613e4274817d02f611b48eb8433001616ac6a48d711c72182432382451e0a354c955c7470f3e4e1c022524b84e224da782c5df07f538e60be817b08da475c2ef83fb1a9211b40be817b039e0ee4015805123ae075c7828da11d364ab48ef40b5816a3752236c0451a92015c71c92f124964aac236524b808a352471c92f100ae382c00293791c2216d4864924aa6f3011400280571c16352471c92f11aa61d148d1909d24970f746fe4e39805e05f40bc85b900c2485c77e800523224de26b8c0451a92015c0be8179249600bc6b892cb25e216e40308e39242e00142209379888638446ab939b01e20a546fa52f189f213c427484f51c023bf4978805f00b63ad471088511ad14bde7448e391bf94b2e2ef817b02fa4b3a6b8cd49008a015c92585df02f605f4965846d1c16475c1fd446d9dfa4bc402f805b1dba38a42368d70a597015c6a4924b0bbe4b2c33d52c38afa1922956c8352346054c05a92ac9e0b0ee4782883523464b0c84e8153016a377a782d2d7240216cc2db8d7f1e094b2e9308d52a58705ec0be81cf23ae00ac0288dab213a3682956c17b02fa371c6ef91d7213a37526a9c02f25de021c02f805d016a37242368d52a55709349818efd0efa016c02e879f054a09c405a89371aa5492e69a8f6723a2346c0199261204f021c02e9026a3a33d9c1dc817b02fa073c01580511a22054c813c0b51a2d3d9e0bd817d1a5a3d9c2dc806123ae4c2c6944f679a3634b471cc06125ed37c604b84490ea935266648d4919d2015c67a8cf10b2242748d188350bc216cc2db85b91a1233b46bfc4a123653526664804502f605f46a445c1878e00aa02bc04502f605f402b85c1199233a46a4d1d71396336a2e0c0450b8234a42f5802f106a20ec8e692592606021c6fe816500c2017c7358e891ece38722e0c04502f605dc0be91d70b82346c2c980330bd620d48e681e10576056c0b08d171a22014c92545c18b82272e9d393028b8305f40bd91d702f605e40ad85c0938335247098efd25e2017c02d8f051c7a11b46bf405780ae0112447c06107a9015e93089cb1382409c01a83bf08e611c402b8d25213a39ca02bc08700ae017c0bb8e39255a362a02bc08700c2056c0bd817d03a2474410a8df11b4e015c4474df182ee05e46f851d182ee05e4043815b00c247446f8d337024e0b846f851d1a53e369a7b8c17b02ee014409249cb9382332467289cb0b6616dc2dd8d0919ba3c848de821504e2336c65fc24d2169272e2c8817b02ee179c239883519a247342388f3d1a0a336c1708051025527062c8817b02ee27042f38473106a47340b28cc919a23cf42388cdb1a0a0144172812a93833dc42dd85b902f605f48e6847302ca33246768cdd19a23cf40e88cdb00a2223e1dc802a87a7182491442558b724802048c3b707720fc2022c17b02f2051c0488dcd008a09540a8c17b02ee0492022c0911b9a0544022825582ae36420a8cdcd02b6338205ac17b02f20542048c0b51cae09544e5802d1a4213e40bb84e907a6012402380451c8e37dc6c88e4f0866427420b87dd0e72078408a809114690f4e05a8e5704aa272c0168e531a4233841e98087111e270472049cb8b22164c72380551bed27064e086cf1ccd270692c883b122b16dc2f3488f8e8a47348d1888f1c8e4274727488f80aa014c6fb803d1b210f4e0bd817900c201747258dcd02a3128c0a842559ca602d472b8cbf1a4205ec0b8817d1c9e223c01581cf03a237dc70a80390b2616ec48a85e5106a) (q (ReplayFast.packedGroup 6 0x110c6b242859a3a3434110c44304f2258a0f8c0f7001103c61dc8009008a34b4744841701ee0ee47108347067a0a646b4827912bd015e004817b02fa015c75283b901e2073c023802a81e338946988009008a0d1c19a833d04ce001412680f7053235b413c8b29011a4e1202bce250012015c698800901e201120f3c17b02fa2414483802a81e3171c036817d02f203c46b68279250a1e1c3cf82a50552091412683a5000a39cc0238221127d015e1a3833d01ee0a62004c347067a05f40bc81e70872002467882851d4a01842cb80451a62015c773834702f60cd40be81d103e2099c00285c1043a39cc2ae802b076e38e4746455d80c215722e0c005049a3a940e8817b09e213d40be8907005617043eb8f210972377c7688495165d17060028ea500c239cc2aec24d010e0a0c3a2859d239a3a3496892f083e3011402b82851eda3b9a0f3c00b0c12011402b82851dce19c42e48669001233c475280610b2e0d1c19e81e705324e3471241e7801618240228057050a3b9c33885c90cd20a5407d40a78b8e485a004c1e70b2e029c0228057050a3b9c00581f1001207e420b8d2d0aba17020fcce8900c211042218e9b1aca182433885c90cd20a549c68e1c8013029c0f3859703e201142048057050a3b9c00584f9068e05ec19a84f1067a13a427a817d02f20edc8eb8267257617043be8e011d6a09340fc84450f3a1e846b4874d239a496407881db010e0a6c00481d1016200ac08a80531b4d1df627c84f109d213d40be817900c211042218e1123a60934078808704e24b1a2e0c8511a59165e0bd817d1ae2475c78241f183ce0a140f88d2d242e16fc6a0938f01f507c60f380a70812011402b82851dce002c20b877d1d1217040228057050a3b9c05384170efa079c744800b03e219c42cb41f1866a0d1c13381cf02f605dc0be8a9513ae00ac02881f11b420454619477d808a029c2048057050a3b9c1a3817b066a05dc0be91d704ce17ec7e741e7814e10240228057050a3b9c005834702f60cd40be8cc919da105c67483b723ae099c66d92bb049a340422089410056014c3be8cd0814f002c0228057050a3b9c27c817b09d205f40538cc91286336c8eb843319d21e2c95d8671039e05ec0be89c30056079c5b1478b99da00ec0be81791a0211042df8df1022633343fb87f501e2468c42582710f16483a4a1c335068e075c13380a719920114126800b00ae0a14773817b02ee1df46688943257648ac904494399da05ec0be8d0108822eb44a08943252a48223bec335068e075c1338cc9008a093401c828519da015c773833d02fa05e4086894b1a021104596877d087310e407d494b866a0d1c0eb826719920114126800b00ae0a14773817b02fa19c495d9209076e0f1c4a5802a83f305f40bc8b87054a4a0c6b440a7808a015c1428ee7014e07e46964851888235020fcc06102f605f40fc8d1b23ae3c1469480870e8a1d1c8d187f9241e044c2aa8d41242e1576221938f1a1907e6030800b0b3e0d1c19a81d70066099c04387450e861d1c8d1920b0ff2494469481131a82182433886450aba34747ea85c727363432053c04500ae0a14773800b09f20d1c19a84e9005e07e40eb919f04ce029c2198e890b834aec2cbd1911d35029e053804503f20cd41a381d704ce170414281771656292449e80fb00a6165c4288da696570edc19a834703ae099c0228057050a3b9c0bd817d078e00ac2ff894a90a300bc03091910506021c2aa8745239a076c9cd811d1b1621446df45c182f605f44828b2b120e170490441f9808a015c1428ee7001613e41a3833509e213a427a81f904ce3804030802f0b3e46440438e110e86182433892bb24161914904855d1aa507e6053804500ae0a1477384f902f613a40be91d7086607e4300817d02f6073c0bb8b2b146a245c015805103e2369c08a8b4683f30184053802f2556021a089c44108ad029e01780450016015c1428ee70b3e13e40bd84e902fa09141268dd90e8a1d0c3a3920b0ff2044c70991d708664aec0fc82231cde018405341f982fa05ec8eb893f00a23c0422b84411cde3a246d381f908f23ae2780ce9b23a23a0423c81f91e01384e27c84f109d213d47008dfb00c2354c10e87d71e42371c40f8e129aa701846a941139bb21d0c905866d0e8a01141268245005e002c02b82851dce167c92581132322029c70886090ce24aec32292090aba354e6fa8fd50b8e4e6c6ab455d876e0cd427492cb2451029e8c883b12346091401784f902f605dc27884e909ea05f48eb843325763a6c90785550aba166490b8f010886354c8e98dbf273638d410c80a68227468c126824509f205ec0bb84e902fa37fc8eb84331d124aec1d7920f1d6a15742cc84b71d7238846a982191b4e029e51a80a70225492e0228057050a3b9c030805f1c4237fc10c893f00a2492a6ecc045049a091402b82851dce4bcc030805f00ba38846ff8dd9043224fc3eb80512435492e0af8da6a3a3384474092ff1b7d3b9e0bd817d1a723b9c12691d08227044c3984ee79a7233e47618eab02f605f477391d1a59e3832773d1d100c200bc0be81792322021c1418ee70e8a15543a680991ae64e6c07882951c594746030802f02f605f40bc84171d26475c706824d010e0a0c3a385550f3e485c22192931ae50a1602b82852496) (ReplayFast.packedGroup 6 0x1dc40c8d7683e3035404580828303016409f8e3100ea01ec03f8cfd1aee37a40c08e97006a396c13c8489010e3b8c3a1866d0406171417b8efb0d9a39f20c0c07f00f601d467e80591aee37a409f8e31001634f402683df1dc6056473e8e5b04f220b43c387890f3e49641528087048a00c470382dd1b7104fe09f807900e6020403e8d771bd207c467e821703010a161d28b54842f4bfc0a98db883e33ac477185b919fa110c0058d3d242e00c493b8db8827f002c69e804d039e05ec0be91d700560ee4037813f042e08641fa413f82fa05ec0e7800b1a7a013401583b91d620a146bb406f801603d469e400b814a1f746bb88270d0a01bc67e87dd1aee02944238ee3001600bc02f80870e86482c3a281cd09f213a4052843702ee05e403d80771d6237a40f883b10b8e0f541118141027e2adc50a80a90e61211e0378cfd005e017c043874523461a1427c84e9014a10dc84e93011d2d1a160378cfd005e1f7466181711c1e1a147718593108e38c402f928f010e3bf486548478fba35dc052807900151a163ee8d77014a1a14413ce3100f20022342ce0f104e3a5c0378cfd00be00bc3ee8d77010e1d0c336920b02f20f7c1f48eb11db2171c34283d5040637a424382712189209e0378cfd005e467c72d406f8fba35dc052806e8fbb02943ee8cfd104e110c75880750015209e4138e3101aa13e427480a5086e0d1c19a8177067a09b472d829904f229745f780af1711209e3ee8cfd014a01cc00547dd81aa02943e1c08501f504f63eb85cf09e213d40408f2123660f8c25940dd839a4b14336820301ba157c09e800c8f4314d40d2406f80de002a3cec07b126d1e2e8fd920e8efb17ec33d47399c9e3b2c37dc4b71c4919fe19e91c48c0f393c2208e4a8b830b0c22284431d69165e04090c08873132c2a943658f960e9a161c4f909e213a427a8d6d23a611046b442518daa1c0a0f8cde90303056473e40d78302035c2fe8ce103e20cd41a3826d199233f412984f909d233c421b84191765035e0048ce101ae333419a834703e209b467e8cc904a601dc66b8179026a2aba10fc27b257e12da0f8ccf10302002406b8ccd00ee335c03c8cdd00f633b4670830110b2342468085cb0ce2182407486688303002406b8ccd00f633b403c8cdd0b8e07341d8807719ae32ec6648ce1003a007c0b88cf903e209dc13d82731a0233c418090c91a1233a42e8821f0c2e18242d488270b12341433f858f0bca20d44198837239a20bc905930305ee380c66d8ce505fa10f484a860719a21f0c128818105860e8c37d8364843f33c46708cc909f20d1c19a84e904da33f421b825308324c220f8cccd00f233746708cf900f633b42e3807700b2007410187850f0e19b48d1879f1066079c67e81f119e2171c2f28859213a163c6808ce91a0a18242e8882683e3335c66e83011a11079e12982a4825710443e240d781aa03ea02bc17b02ee00c46b892e71a21011603288608013002402b80d70baa04ac0228ec3043e1f6a022c00900ae0744095817b02fa10e40228047005605dc44381171ee236aa022c12b008a10e40048347066a099c0f8808f03cd10e6004805703a217040958e8d0b2234c4022817b02fa085c00290bd239a20d4046802b07720954752412b8012015c0e885c1008a05ec0be812b0872087c10b859707721df22cbc5971d26383420b803b049a167442392068b2f13e427884e909ea165c84e90c90fba16e439c93031c01165e7448dfd0b7211b221cc0570422035a095c05701ae04ac21f800903a234340bd817d011e00ac1dc8d2d050b110c48e412b8012015c0e885c11a52087c10d82171a72349468d808d008216440bd817702fa00ac1dc8d2d0b72179441a91cd03c200f415d812b1a21035e27c800900ae13a40e885c108660a1406b8335068e085c133800b011a10e206bc00900ae0d1c19e8597008e231c06b45978012015c14284f909d207442e0843300160d1c19a8267011e10e60bd817d005615c42bf867b0c8d0a160048057068e0cf410f85cf01af035c10741f19a62093400240f18236484202bc1f1066a0d1c2cb826700ae0024022800b067a0a6421c80f127460a143c5824d0f3a4c0c3bf91cf0f4242749d047a18092024c0f3479d9ae609e4716478b9bea09e46ab42858c12478a078c04508720cf41a38299050a0cd42cb8267001205dc0788935111609340578dff12ba0f8490440f1801203c42e0c17b02fa0edc024802a81e3015c142800909f205ec274817d086603c4047802a88730cf41a38299050a00240228d2d1a3a343413c83b902f605f404785c100550a1602b8009008a0d1c0bd833d02fa0a140f8829908723474686844304f22cec4b0877d811a00aa21cc33d068e07c414c84f9050a0cd42cb826700ae002402284e90f1610cc21c8417011e05ec0be802b127a1df44db478b82f605f4024802b0126241448d877d849a110c6ab45c18126242221ccdfd1aca3874126844304f22e22154c347067a3d9a142c1f1066a0d1c2cb8267001613e427483b70866015c022833d05320a1415493a3257610e22cbc0570012011400584f9068e05ec19e84e902fa073c8eb80470866231c01580f103e20a6414282a927464a7433884398872356c70e855d8886019c7b144398b8e09e46b290c91ae50aa64af8963082e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d400440cf80ae18842e7800f0012002c2cf86090ce2033a310c621016a003c004800b00ae167c416800f1c4200b471a82a90b7e241c6ad4621816a003c004800b00ae167c310882d8c1219c42e480cf819e182400a80170ccf0cd4274893d0cc91886100802d001e0aa42ce8d691ada21646bd459d80be080404387430cda482c25b87391faa3ad205ac00f0012015c31083e300be1734026804b009e00b4007800b016a16746c4808703e21d143a18245234619b492884b708124aec6df459d80be0134016800b010e1d143a191a30cda12dc2ce8473241e382c76e840903e2091495d459d809a002c2aa859d040638441388015002e167c19a84e90c1219c4333893d019f190c0678644816b02d46d0462180ae18841f18847105a05840af8e76905b13d400785cd002e002c278882c908f015c00780090c42002c02583e30b9a005c27884f51b5e05946cc882d843a1f5c9568847096646c2310c057001e00240258e28816b058474881530169015e02b86211cae20b47498035165638b45968eab1652171c02f8087129635243a14b298c422cac716805f00ae20b4749808500162ca470685ab0fba09940ff822d05ba0b7c6da84791dd52cb63108b2b1c5a017c02b8e57105a3a4c01a800b02ee05f4596800f00f62ca46b980871c1a1d143a18265234619b406992850812487a596c3b90c42015c0bd817d165a38340e7804d00552cb602b8b2b0c4238b402f8b2c9657188402b882d1d262cec1dc8b2b0d092cee4168e93006a002c0bb817d1d56018459d8e0d04ca01340698409010e3b0c3a291a3241e03d42aa93191ae52cee0308b2d905a3a4c5948b2b809636d40af8e7908f211cc77586d51da92ca64168e93136f167401a817702fa021c0f88745048a468c93280d2905b002c40ec5a9009e2cea3bfc05f109d188602b8b2b0efe013c025804d105a16442f5800f02f220d441d91cd24b2021c02e862105e2360a310c81d0c4120b60bc8da102a60bc46ea481d823607823c6c5bb0bc91dfe59589b70772015c005817b02fa1a143bf8409085e1e3440e80870e8a1d0c8d1866d1652480c6fe8e1d039e20b4015807b12c120760bd817d00b2017c01581cf1be91e3602b8b2b0efe26dc1dc8685175a002c21784090e8a49648d1883b24061e3470e477f936e0ee43428b2b00ae05dc0be80d3048a2cb440e877f24b22eb6043805f00b603d46ad4b2d801605f40bb80d304ca0ee43428df71bea017c2dd80870e864964336883b105a42ec9008b2c965726dc1dc8057010a002c0bb817d005a00d4019803112be1a14595842f01a609141328df524ea42d4596c96104e21e72595cdfd1b4216ac3ee826503fe0b7411649b780ae002c5958001005a00d4019803112ba16e44db8b2d085e4bdc6d0826526d23a7c07a8d6524a6110c9314b2d82ee05f406982651bfa16a41e449b7936e002a595cb2d1656002c0bb817d1d4a01840438745234647345d680d3048a20749cb89b6975b10249018962965b2cac5968745010e01845c4c05b01ea35a2596c00b09f205dc27884e909ea05f48d191cd17122cb4901840901a60914132881d272e38025c4c00b0b522cee21783c8965f16e42c7925e965b002c97b8e8903ae16e490b80f508862582595c04d0096013c97b93971b4e057c23c84731cde3ae436a8ea89653102421792031c8d257e0bb817d12bd26de4b1817702fa034c132800492c710bc746495d89f205dc27884e909ea05f4700895d1d1125860bb817d1aca25746ab495f805a257a303c607242d257e01a80331c8e37dc4aec42f04ca034a4a5c05f001e00b49cd4943885e0fd2445cdcd103e399a3e1c5a907e9015e00487c300ee003c445802f1a2e056402b8d249117002402c888b0f8601e403b8943129638b46f280870b8e1d0c905813b07a9252e004805925f5250e7558d2d128300bc97d493f866a13a449ec12d09e20cf438a4937848a0a9249acd571ede3842483c449242d222e004808510c301ec07d406f9ada377c6988e2510c200bc04b827900dd218604392ef00ad215e3048671254d21468138e148fbb01343ee4847868e0cf48d793131e4104f619e84f110a2471472f87d71b9a072c2e781d10b3e0d0c27a8e67027a1b4c2de870b1c9612e4731868d07621254340859b108d21462e781d1235a1b5c778484790ae27cc3018588904f175494e47dd8b5609940fd477b811604fa110c12505dd085e0bd817d0afe1604015413f81f20022005c00b1d8d01be06e8742801701bc00580f91a7901be67e800b1a7a085c027813f1c1e396c0378d7700b600cc1db80870e8619b41108eb10d0a38c486183df1dc51a160bd817d03a202040154221827e383c019806f1aee016c04387470ff205f40058d3d042e013c0bb8347066a09a406984090886115a10bc13f1c1e3a5c27484f9086201bc6bb800b1a7a05dc0be821719fa016c0f8824501a6012c6dc815f08e611e473e8ed90daa3bd210bc347066a05dc0be804304d2034a0f8c59d008206063bd9206827f002c69e817b02fa073c026813f1c6206048eb802b1d2e0ee4758806d0b8e07c4079939d19f907c60058d3d02fa01340bd81811cb6073c01583b91d6204fc7188347067a35dc14c8220830306046f482171cb506060c0813f025e01bc0f88d76842f0604758813f1c62) (ReplayFast.packedGroup 6 0x473401e86d519c9029e00180d7005a0ee40378685018a05ec04081d10172002c1ee8ce90096334423c8d050b4e1824914869b0c9101be1ee8ce907c633e46708cdd0b7612249008ccd106601ec336806f0ba61e748d982710946080c0348cd680df01ec154402d8ef600b400180d7001620741fa402d8bf6000c1f78ce1001601bc01686090b92029c00183ef013f03d406b406f80060fbc06b800b041e1b5c1f78ce519b60cd41a186010da20ba468282c11699016607c822680af05ec0be8909121600aa016cced19e2340442c8cdc8007000c05a802d00ae002c037809f019e083c6ff8033027a3ad402c80ff1d1101660e8800b02f605dc0be83b7085e00ac069805900f209140438d690e8e09f497c413d813e000c005805700de033c1078dff0b9e0744016859f0c1219c407f8e89076e10bc2c4813d0c8503fe5c489b6819f02d4001809f00de00b400580570b3e0cd40bb833d02fa388402f80cf039e075c3ee826512ba088c06980351cde102404387450e86468c336920f096e0be42cc8eb51d7a3ae430486710b921a0c1d28589075a26a2067c09f0006388402f80b500de002c02b8dff0066021c3a1866d096e3ad430486710b9203d4053c347067a481204fc06f01ea0ee40168685013e017c02d8d5a813f0cf41dc802d0d0a0d1c14c80b502fa05ec053802b039e085c037805700160f7c2e69297013d029e037805700160f7c1dc802d0d0a02d41a38177067a05f402c807f00f60a6405393a3013e1f74132822301a610240678035010e1d143a191a30cda212c90787390aaa080c6ad8e350aae111432a40cf9baa056473540a78b9a4a8204fc0a7013e3a3439c80352581029e0bb817d1c223a6c01981f1010e09143a280d32346497204fc17702fa027c12280d30812029c25b87870f121fe492c8457010e111401a8d64814f37d470e8033244e494204fc21f1bea07c470e406f810a0024430802d016a000c004806f013e016400e801f0016015c2cf80851a5a00bc04387430cda03ec03c8e21096e3ad430486710b9203fa037c059003e3a94342807f00f6377c03781591ce5027e2048009010a21840048059000602d402b800b1a5a033c01780870e861d1c33687f900b23ad425b84571c4201e42e0400380ae027c017803100063c146b88d1107d24bfc69a81651a49000e0058057005a027c0198035000602d42cf80a7000a37f41db842f01ea258440c84430eaa37d470881d10b9e182433880ff8cca03fc32140a78016015c016809f006a02d40bb817d04ca083c069842f12c6387440c80f51ac9027e04f80a700c20f2c05a802d00ae002c0fc820f01ea021c3a1920b126a0a0c16185c11ede3b2a141c061010e1d148d1800b02ee05f490b894b0b7e09140698409085e494474d420f84321f720fcc0f5041e0f2c90b82c30b821674712409f814e002c02b859f0c1219c404f86430196191204fc0570b92002c3388609014e0184016859f010a0d1c0bb833d02fa04f414180870e8a468c334827101ea0a64914845501a63db420481f924a2483c6ab809f0aaa4c620fcc3b700c2021c3a387f90016167c30485c905060f2c74681f908ad115603080870e8e1e7c49b80b48507007c91a413d8b9219c430485830b0a199a07fc609127d029e004800b00ae00b405380ff00ee01e400e859f0b92007c30485890ce201840438743241619b4334866504e2104c6e4881f0d7238f207fc5c90c1219c41a3833d240a002400e859f0b92007c30485890ce20d0c27a80ff0d1a1a7434d92e3245a191207fc01d0b3e172400f8856814f018404387430cda1d1400483b1016a015c27c84f109d213d4053813d00fa11542aa85610b7e35048e98ded0506025c39880ff02b2474222ac4f909e213a427a921708aa474c2218eca88ab11042248d6c814f018404387430cda002403c80a708aa110437d445580c2021c3a1920b001201e410783d500ee04ec6f6420f8b7e171c71a413d879621449d18412814f029c90b85bf1c69033e00e801f0b3e182433885c90b121994278833d23ed02d6727802d016a392c02b80cf07d2391c01a820f0b9604f4463420f80ae033c3658057019e0fa47238035016a392c73385c3041e181c72f420f816a392c00580cf1c9e015c1f48e47006a04f41078e670b8618243389217088619a414a8d5e841f399c0bd81791c2a0c040a38dcc827b399c2e18061010e485c3a184432416357c03b888a819f393c00580b51c96018402b859f010a0cd42748e5307e60edc06780091a4200740179191010e270472f87471cce182433885c90ff204b42a5864308121154221866901d2357a067c00b005a02d4725806100ae05dc0be895f085e034c12282651bee021c4e087451cce4734903859b0d8a398a05ac057019e02d403f813c816b015c1ef83e31ca602d409ec15b1b9902d67298e47001211cc93e8d90805b003c004804b005a36440278e4700ae02d47258473019f0f8c72940b5801e0024025802d1b2201346fb800b00ae167c030815f1c8202d44168e151cbe0aa43a48d5e816b0874790813c805b003c004804b005a015c1a3833d016a18842e780cf127a0a7c107821d24362ca40af800f0012012c0168dbf120e353a594ce811ac6241e2df890692971d143a191cd241648c42aa85bf240e384249ec00f108f)) (q (ReplayFast.packedGroup 6 0xe2427a4e9380aa3f62748c7650f520b1a746c1410a5e0c1c98b81a29d131ea43b84e81a32e0b2a6c8c51106c636441a14e7d84da09a402690aa9cf31aac18349638cc2258a73bc2eb00a20ba2739c5350722068a3d0c3910f4139be3b588109cd7012421a4e6786262d62731cd070dee33fa72fc3d707f1396e1bf83a69caf04ec09a8b149ca7080409783029c9f268438e89fe9c97081c14e4e478d661c32720c6f3253138f671c807d053132ee3788cba9c730a7c10882989c6b0dcc9924d09a30614740bb932d1a12182438b4e318a321c143148d089c5b119427d4e298ee238963ad816a9c430b9c2d782ea9c3b01fc0a64e15978e1c745e44daf8a5e12fc6d74e138eea0cb2708c2e90b5633c2707c7710eb6059a706c8750e1901ce114822f00e646f2201c403069917fe2ff822c9c1714fc0d94e07810a05a2700c5fd0cf936463b58d909bff0e5c1d64dfd8cb61c4a6f6c45f0aaf14bc2ab4de9a1e605ba6efc50b1bbd379628583551bbf045c0c34d098dda11dc38b85410ba23422595c6ed06de2cac13484e905be1c1a6ecc3c92602013c1334dd58af215fc3324dcd802e00a40924dc98f5e0c0a353c36f0d4e18f43804da19b421dc26dcc36322e136d623186bb0d3a33d26d7c45f0aad36863ad816c9b2321ac37e4d8986c645848b842d585aa0d326bdc7af0ec135de0d480a2884b01c40a641f383e61092106c20d235e1c4a6b9c7ff0eb135c603987da9adb08bc114807324791d4603987508eaf1ebc3ab4cdd8736337249ac633126935a625f91749acb04d41834d638a6a47f26afc13b0d6603fa03cc541073a01e26adc3731a6d355e31b845486470c8c1d34d538ba21b0a6a7c1e504d53376331866119b9352635187389a831a940f682ec9a7b18e413542c18e2e195c1604d398c6e4cb2684d179025901e603c8d090e3134de31a87049a6b180437146758bfa19d2670c1d519c134c611c839b0cbe0bcc66685d9231134b627093229a531bcc11e834c8f270dbc0f986a505d10bf60ba916d0f260bf417d4cdb81a2336a692c6ab08ed34860f986a505d90a062fe81e5045103be1958281060903b607780ec9a3b096c3c887669a3703541414121823e04840154d178a6647f2688c38107062b7241fc60904d101e61ed883f00f20a0a686c7c922da216c64c4d09a22a20fc03e81b29a0b04ec0b54d01814a0d0a67ec3c516590d1e1a08333068e332267cc34106660ba2076c0ed005533d615a868c99e30ba4175805103f51d763ae87ce93eb27e44fa858899db0ad434e91e899d314342888a8899cb1afc8f24ce1856600aa66ec36f22e6460c15a85888f33216c1c6879885fb0a1c17e819e99b7146c0cc4cd78cbe19ea668cb2d001e01248d983f8999b0a6c661829e8807100c20282429993460c848834c998701e43ed4cbb856a0d325f7c34d230608f42c44b2b86de2caa5d6c1f304d52e268b783a6967700840a641dd906a47340ee4b2d87f60fc403a91b2841701cc1054b2b84d20b441a64b298c961c662a0839d0e3126de1b7851b01a2066416e826a92c7198c2c44961847a491a4afc7c9074d257632f867492971ddc22b493f83da08ba49ec74903f6011c1fd46918d2220ba49bc1e5045d24d61b781f3121708e413449078cb219742c448c78b7649b226cc4d109b1222e1af915e85930d6416444f18a4613c2430c58f1229215e030923081e30d74078485188a64ca2416c52f26fd209e1ad928a902f0dbc97447b980ee1ee23cec05f25d51e2603292848dd71bac40b466786be199a22ac37308a90d0e1b183428f0f0104928441380da104a3bdc5d326091d561b0932e85af01ac40f420f8b56083a06bc2d701ad02d62d680b48d0b0ee4342474980aa3f5a39cc51d26b108961128efe8df7015470346878736198c10391888ccf143c9bd46558a1e38149bd46218a12045c1b181868c0f144c2a942a98bfa0aa22e0c13522cd167632f87168ac334dc69a84fa8aaf47cc0d144f986760cbc13444f58a5e04dc0d144f1897a45d222bc3ff0a0e137a22ac6a30e0110ae1a0833103ca09a2212c36f25120ba21a1c51103110c2e19d832f0c7209b2184c6410e090bce1cd865f0e250b0e35e92a485830e742a087170e2a196c95242a9818e0dd40f2831b22fa08bc1a08089011a0b9c08f823a85070e748ed421786560dfc1d382f3050d083e026826503fd07e6212842b09f505462d383d2827b16e42c892491066482c25f888e81ff0c2c193830881af040c34340cf80be42ea05ac0530791027e30485d30cc9012e26486e0807b01b4868402d8d5a20ba005d2790405000e001802d0ef6002c67680b507be012c0a88ce9007a33d2025c0d707be33a467a804b007b11cc668400b816a1dec0018cf1007a33340168cf519c2035c005817b09e213d40be81790796110c40c8cdd03a2033c67483b7009e00ac03e8cd7096212345868b690bfe081404f9232819f0f2c1df83f2816b1dec01683f9005a000c3bd8cf919c200f466680d7001605dc0be83b9016a1a1466e82790912430c6748787085e1e7c49b80d2816b035c053c04f07f5027e138827d04f234044138cdc807b000c3bd809e805b00f40168075027d01be0658642807b000c01683dd19d20f8c67c83b900de1a1406b804b19a2013466d84791a0a029c68092d7106a) (q (ReplayFast.packedGroup 6 0x1bcc37881cf0e8619b425b8ee90ba616249dd81ef248236da101ccfb1d2a00d47178e591d5e171c90a82031afe35d2101c5c7006a017c3778077271e1d0c336920b040648bc138848724d647647778db7254611e476b86d51dd94856717805f1cb2485477453c99c5e017c72c93b70df609149e485d1043e3ba29e4ce2f278e3abc9db805f1cb217749e48d3b1d8a4bcc40c87431aea4f2e905922f090e4aa29e4d3c71d5e4edc2d98055076e073c132805f1cb21bbc76288191aea01dc04e802b020236dc01880870e8619b433e925704054f1e9db85d31dd2091402f821f1cb14f160498eca9dab1bcc37883b91da94f0e01780311a291e6e152879b0f3e19b441b84130bc6163c71d53bd8de61bbc9de53c18bae12b436153bf9c4e01b475353bd8ba619ba9ddc6f30de2073c9db85891d2a16bc23c8eeca773174433753b78de61bc40e783b70b6216229dac2710cdd40a61dc86f30de2073c81485890b66174c90091df1d3940a62d585af24da16ec8148e3aa4db49b49298ef6a76716e42dd8e22a76316442c78ea08f1710542ca878b08b54ebe032827900154eb618c91b6a75717242ea822aa75310542ca92310002483a005c5bb00154e9e1c18351055e0e9c93187c89c1b14d41c7885b0c9e1dd470653a5822e38946ef53a38c7219e266ec6ef19b94c961b9851526494e861cb8714a73b04d48fe83111c514e6e0648434a72f2444187890ca72300cc043538f80be021a9c6c80d093d48be2e3922e9093107401d8848a71704ec3e953898e3e312277ecefd074d4e1e19d833307594e1607c8434a7070e5c1b383aca70306149bfc7f30a994be61b392f9075949be289926f0aa5194e1b687008b7b16f432952db89fe148c96d9356a6f736e494d81a2a6f3209c94d84f4a6e70db469b536f87361c4a9b4c5f107e1491e3149246a6b3036c948534586b6061a140c31b05013f7e0338fdea5d70d54975521f86ee487a674c50319d14cd61ad936e8ef701fc3bd53278066001206ec06301b94c8e1ac932681cb01dc072465586be19522d0d3230edd0ade0bd82b683e716840f9532f95622082994c35f03114c8e3b192e6a5d70d7c97540198032003c06953198a4e14a42918b1aa62f16b41e45313870613d2984c5db0b114c163ef84aea5f30ce419782e8a5ef041409252e3839e4b8a978c51d0e0d4bbe1fa83b7078a1622975c36317514ba63b4822ca5cf0d540c452e383a609a296bc5ab0c914b462d085a505d14b3e1c98768a58715bc96152cb86e2338417582e9039e0482113c1cf044d4b1e563866714394b06062802aa57f140c2828a3ea55b15cc2c086489df316ac77c41df8ad6077a955c5030a0a14045464bef86de2fba113c1d1044d4a9e15982ee955f2abc55a52a586aa0d4c1ab8a52a5431db40d1529986820ccc17752978a06140458452958a06140462a4ab1a2da47f2557cab105462aba949c523092d2cee00c8b3aa51f3a6c945d29b1d2d498e1c6817524c538c61ce8e30a5130e141c18b209d8705cc08e8ec31d354a1674b8c38a5070eac8315281871a13d2919c179246606ca93cc73925024cb293bc5a70c8d3f5e1578fd69d2304747488e9aa4d30abc1ad81151ac63a2416352658d1e1c0a931d16d0f5e0bec0cf827f060549761579166a4a3167c2d386da9b4304dc6d05171871245c2925c59f231948f62d786a8a46b16ac0ff52338d160d326a0c31b1a8134261ce81770dde0de4684522d873a0a840a64e9f86fe3a7a913c1fd003615bc15c521f8c7a1a843805151a2a24cd437f4e3182f21bbc8c18e308d17041c345521b897e30e2345c68b057148461578e8d87123a32904c17302ea289266dc37519b53b1e09a8ec6a40f1a3c37f4e478716391a902c68f1d0147de39c8aa2a3e70e2c29a91e5826a383e70781a2a3c70abc74051db86a20b2a8e9c11b219546c634784bb236147461878bd8a37f083c117518ba31645828d8c6ab0db1465e35d9196a35f1a3c36c51ad8d761b04313519f82360b2a8cbc6c126ed45d613983028d13175c344517382364d5a8b8c7710f6635928b3c23306b21caa6b2c2af062235928b0c35d0df9457e2b585ab00e543ce2bb9268a1971dbc3d382caa18b0c44165478f8022008409442bd8992465212cc78f0e560af412c50c186ee4b2a85dc37706993a7e1878e9ea15716ac3214e8186b63a0474d5095a536209a848c311060d409e05282669fb30e1c9224fd7822a0d6c0b98fcf058e134c3de4fd5855e0f0a7e7c35b022a3a444134f71872e3b9a752c35b1d36465c7524f678c6e39f43804f638e3a2c7a790c38b1c8e1acc09d9236856f1bc415b834c9e0b0c441634e478a5a391a077c0ef0e193c0630b8eff8d1e1bf2184c37706113bf68bf8e9a9df7073c0e882289c9f393c4fd4e81823a3a0277ac6350dfd3b461d88ed09de304dc0b54edd8a323b72775c3931dcf0c741d64ee386da1c0a76ec63b1db31a8437f403f8a321c1438186290c7600fa76ac5cd0b11363e6c78d930e551ef63d487bc9da301b48df84129d9718041164ec787121ebc8b68303033e080406a82989c4b38943b24ec38ec21d9417d87a926713af625d816a9d73091c1964eb587060e9a758c5a503f93aae30b867c9d5316941354e9f9d3e1f4a752c11d26893a7e9b983a69d370d6c285928a9d2f) (ReplayFast.packedGroup 6 0x1542d893b70406082473881591bb6057c6d491ff020246e493e91dd1aee4b2a09ec11300d2085409e85ab03de07b473f8e991dee11e40ac8dbd248237aa09ec13d0162044c04e80690de61bb40e782031d763a2c9298035219220d469791a3240610242f48eb284071bcc37883b9261104f604e806904321bcc37881cf1d5e3b941dc85db040502c6089809d00d2085410c86f30de2073c2d993b7027a02c47578ee50772080e2d58588816301a410c8215013a044c2d993b70126073c09e80b10de61bc42db81b10b5616241dc83f4836339fc0718ef708e2056476d818d1bd504f609e80b19cda3a5474585b71d4605646eb84ad016104f62d98555006a105490791a3106a17ac73d8eaf010205940ac8ed725c2379a089c09d00d2085410c80930de613dc37884e7039e33ec6738cef0772176c9db858919d6162c2d585af03d207b467f8d070bd620d4422885319e610c420a81131cc6187a089c337067e1bb42b181130d323b9c18a8c5482271a5430d8b92813b024c04e811319d604f4679418d894a02c209ec0690432024c04e8cfb0b2216e492490c9106a20cc66591a32416063468181b1275204f42d58cfe8363175437986ef088619bc14a8cce827b16e437986ed218e4ea40008cff027a480a0c6c0690432024c04e8cfb0b224924419920b106a468c2dc90c919961bcc376844121a24ea40008cff0f3a480a09ec2650279044e03482190126027467d85b90de61bc41db85b1276e48a410385d91a06342c2f5883324163dbc16b8ccf19b233cc22081b1241902760348219013a1bcc378818d076e16c49148ee904061f8c3fc8ec5260210240894203813a01a410c818d276e176477786f30de20edc2d892291dd2081c2d9888f1ede0b5c2438d75219a379a0c6c0690432027472c82151cf6018474a8035010e1d0c3a3920b0f3e063477485bf24621104762418d8de61bbc2ea82130cdd04f62048648813b17ac09e8069013a4edc2ec8209040e1bcc37885b1076e48a42dc88332416223c243883b24b206342dc80611066482c918888f090e110422181591afa43346f7418d80c2021c018818d029a04046d6418d9bc20b5c769413d80d2027437986f10b620edc91485b900c2085474185eb1066482c91884411ce902762dc806100d2085404e930b1cd9027604e85b900c21b940c68035027a080c663815f04a9080e10182e5027a00d42dc80610dca057c65e825584aa1d4c41a88332346482c901888f0a0e117c23f83ff0a5642e2101c5af0de21bb4354418d813a3a840af81591b4647246eb40b18de21bbc2ec86c2813b16e40348215013a494c419920b111e121c736815f02b2368c4188dd6813b018401a8b2e80d301a4101809319be027470f93c5031a38ac36a8e3b0d9e38fc430883b24b202c20c6c6f10dda11cc6c682dd08e248f471d40b1806a11e46c6805105ba04a408087bb1b950276049806919be4f14101809d1c46025604a83dd1c5502569db85d31c6e01548ef88350e9a056c0b08dcb1b1a040403f82dd0246475c37d817f031a02541228d1f005e02c204ec09300d2337c9e2820304460f2c1fc8e270daa38ec2c78061276e015486892491c6e20cc41d85d12416496471f82d7010e372c0188d8d05ba4902034c09d0126080c90a88330cda338c0348cef00da12dc681841304e221042e88d0b060233648618ccf241606c491748418de61bbc3374069813a024c37986f1039e0ee44208cf700d2174c9db858919d616bc2388d0680d3024c04e8ce3242a20cc33686f10dde340c25b806919b235849e08d0a9ac302740498d03278a338c13d8349067e0a6c11186ef0e1619ec6094841813a024c9e28ce304064854419866d2186333c3678d0b0602336425192a8813b027433688331082080a3cec4090b5617a61328648813b4f142f48203013a358441d92591afe017c101809d0f3a20ec92c8833241612dc86180cf04e23a746b38d810602375c03b93bd1d1648bc24391d9010e00c46d14d819d3a1bcc37793b91d4535869d8878c8f3b16ec02f930b1c9117a637886ed05be48f204ec203278a4edc04e85e90f3a174c8ef8e608f3b17a472692d91cca16c437886ed05be1aa22f4d3b700be20cc90585e91cc2174c2e88e4d1cd2431c1808dcf279635842218e508bd31e746b0883b24b2017c043802f01ea348a04ec05f040616ec9e28223096e17a404e82df05ba3c0c6e0858f006225062f29243271d027602f84b7218635f42d883b70de613dc1a584ef09ce073c4a08f070d123adc93092f31a86083c77988c71066482c917813b1bde01dc04e494180be12dc8618d7d276e1aac18085dd1bde01ec04e89411a85027602f820f013a3bcc8eb88c7020220ec6e0925925a517a610185eb04064f1402f90c3276e17442f480cf04e249846c0830125e61bbc419920b245e121c335831b278a088c93590cd1be6343a935cd191be7083c33e4d8180be4bcc6c08d4b010e00c46e282dd041e038c4638833241648bc243813b24d637ca2f4d3b70ba2174c8618d6b1d7e0c046ed926100ee017c97980871a5e00c404e85e91b5149ae03b91d8a42b17ac1014d7f806a4e3a101d3c5044638bc1018de70446024c67d830102b63bbc3678ed684074f1418d82231c5e024c67d8e5927923a5401a8203271e0ee40498cfb00be)))) (q (q (ReplayFast.packedGroup 6 0x44c75383b9027a106c76485ab0c86189c10186891ca2174c713829b1da63b3413d8b4307ae1acc59e441b805a3a9c02e841b253e389a20dc02d1d4e3a3c0348ec50b221e3441a91a30c9a34cc72893af01ea35ba09ece8f005a3a9c0348ec50b22044c02e81cf027a34cc2078ec90c9a468c41a841b1d9e16bc10188c71c4d106e747841d0dee1bb45b2440f8de61bb496b413d9d1e0174026924d03f616bc767840f05ba04f2207c02d1d4e017402681fb0b5e3b3c3ee8ec91d1e330408986e50dda1bbc73a865109761bdc5c18b6507ca132c207841b099233cc5bd8b750a4e0564235880d093119467678e8f08e23b0230fc6f306920cfc37786650cd6175414c46198de61bb485543cf882a31da16bcc77137217bc2c442ab80ce110c86340b79a8a20da016c0b71d1e044c1e5805d0de61bb40168e990fba16ac32486431a56091472485fb1d2a0fd416b8e9d1be20aaa16bc6f10dda0f3c01e892f05ad0f3e37886ef12660b5e1e98e1f10320aae07b8d66807b1c747e982aa805b02dc14283cb0de21bbc1f8802d0ad600f475184c90d8500f605b856b050a3a542c685b90bca20cc905811300ba1bb437782d7079e375c9888e1e805b0a1405b8e950b1a16e42f288330c2e044c02e86f30de21bb4377803d1d4600b41e78e1f0c3e48a21e7d20b0762073491786af0d661cb45c1861916cd00b62c685b91d1e1794419884b106a0ec474e84410c0a19441e78919005900f605b82851d2a163474786f30de2073c3ce85890bb2174470f803d1d391e76142861700ba187e33e8928850b169402e86f30de2073c0f7c5fb125207ba05bc11300ba1bcc37881cf0c3e0a142d280b7082a1e7205bc285016e1eec36886d31d82058c73a47bb88f23b3a142c7bb0c3e044c02e8285106310545b14285816e0f2c02e8337067e1bb437783f108f20a123ddceab0c3f02dc02e8337067e1bb4377861f08e611e476082859d9e1b54142461f816e044c30f87bb0b5e20c423986f30dda3b6c76b85fb0c8520c602e84f709de139c279847310ca158676d87dd0ac11eee05b81130f75187e05b81130c3e1eee3dd810d00ba0cdc27380a5082e066408b8a348f7711e40fe461f8daa0d1602e8337067e1bb4377828483fb017477b87dd1a8d02de1a280b70c3e33cc030803503fa4e5476241fda5fe01740fe479d922e07ba3a9c3cb07e9187e05b83450c3e0174987805106920cdc3a98ec5215a03e413647539d923b3c2cc85b924da20d48d1864d01f234ca326c03b1111187e02e85ab04ca07f2142c3ad0996053a0fec33709de0cfc27386ed0dde0eb421c814e816f01741a2930f02261bcc19b833f0dda187c20a8417016e169497f81fd0c9a1f743218d271a4619c46a183ad08820a12326c64d1ded1d1e42c8ef28c9b0fbc2388eda83fb014402e90ad0b4a1bcc37881cf03fa1f7467f803523423bcc2e485890052031c09241fd8b4a1bcc3768ccb1a7e00d432186712342350a05bc415082e193402e930f00a20f2c1fa81fd016e47fc07c8d271a8e34ec68c859900d60bdc86887471a3e10fc6a147479a76343c2218752816f105c02e930f00a202dc2b881fb0386031c49180f71a76343c22980670ea507f6028805d03fa16ac348c0f91a7d193602e826505ba16ac8438d3f018e049a30fc61f02261bbc02e8b670dda2d94265871b16c102de1a484f701164b2c05b80f70145187e02e8113122e0f2c37986f1039e0fc42d281ee868b044c1e58dad0c3e0d143268db107e611c48f68dc28c9b01743768b650dde1b546e18695168e132c18c814e8c3f017420a84170bd336f43ee8d14868b044c6d6861f0bd236c46ce805d066e0cfc1a286d11b6e219468a87dd1b2a0eb433e83a516b50d166d683cb00ba1bcc3788337068a073c17581fd002e011c026858919aa0fd468a91910b92370230fc05d066e1bb41a285ab0b5e38846de8dc3082a2d9434a8b468bd30f2c02e81cf097617a42d283f08bd312ec1e586f30de213bc27985e9095e3714245891f26d216222f4c61f091a17a46c385c70fbe363230fc4bb07961bcc37884ef09e6187c25887df1b1a19349178db70fca20ec92d464d8d8a11c46e1461f923e16242e583f08bd312ec37886ef090e12346c387df1b1a01b42f492310fca20ec361925b0b9636da2f4cdad0de61bc437784411b8217442c486650ac717ec04844b78c9a2494348414f829e2d7c5ac871b16b9099602890ce84ab47b437042138e162832103ca07141a1c6c4fa41ef8be21622089c05d09ee139c21987dd086102c60e68ed0813b01a40e785b1040638bc02e93c70e9101a60e785a51da9017604e806900ba3a9a034c069042a044c02e81cf040616bc05881ef03da081c109421982b237aa109ce7502b23782103cecf248204f623c8dac816302c402e8e8e8163017404e8069039e16c41018ea680bb044c034809d039e01742d78203042a39c40ac8ddb02be47246d4405d822601a410a82190126073c058813d040e176c10193b70b16084c02e85e5106a468c1048e6d02b2375a02ece951bce00d420a805d1099084e04085db25c20fea103c13d0c2e02c4089809d00d2085410c8e711d5e49b441a91a302b2376c0af8da9040e3a2c104c035216d081e27b84e7260249f421b413d822602740348215069213dc0e7813d076e) (q (ReplayFast.packedGroup 6 0x391474181fd1c3506c61db81b11c2e38dc85a827d1aba05640af81651b96363471584a301c906c602f82f91cd2087c783413d80ba00043a48245276e3acc72e8e330ba6017c10f8ef2807b1bcc00083b70de216c40d89229276e17642e786ef0cf6073401e8ee9027a3bba01ec05d00021d2412286ed0dde2e0401e8b7e839b19ec3778e61027a39a20d8c00b00024edc02e81b103ce073472e8e590fba172469191911cc1073600093b70362079c00585b300ba1d2437781cd0b9217447728e2f0fba016c20d82710cd618e498041cd839a00042d8805d0de61bc40e7885903de3ba20f3c349067e338c66f8cfb0b920a6c681844104f617bc5fe41b18362079c6718cdf10b2340a0f3c00b00ba01840e69261010e00bc0f387dd0e8e39720f3cd2310b2350a0e6c00b00ba38cc71b87dd2322347a0d8c00b00024edc02e85d1036201840e68e330fba016c97d41cd80024edc2e880e38016038c930938e81c700042d8805d0062016c3ee80e31b7a0be41328e7e80b700042d8805d005e4f0c132805a836300049db85d10c960ec400585b300ba3a4c15d8749048a16c43728cb919c6337c68581cd05f2339c16f82651a0e335434088610b1e1e6c41a883304e6214c417920b0d3248bc701850908de124c21e86eb102504f6220870b1941044e22184411af9016e68f8d4b05f2349a016c48b16e5002e000861700ba1d241a4833704da0174000874901964c02000c02d0016016c0168069000204f4089858d0362392470f805f0ca2213c13893bd1d3906c609e805b000200b403481130412468c41a902882273a5471780350b2a105420e920e80b700b4034800102263a6477280350b22016c719818d8b76250202dc113039e1bc4379802d0772063477985d30b1216bc77b80011d3200d40348ee500ba10fc6bc805b010e496441d847110c23b6c07186cf036106360898e99005a01a47728591075e017437686ef039e192c2da818d1c66080c2d78ef70cee48045c08b7f106a12dc5b6418d82263a6401680691dca1644000805f109e3972089c18d005a01a41dc8001027a044c02e86f1039e1f742d58619081e189c10185d303ce105c69d8d431a46347c2c8877e83cf073c01685ab040601a40008e950ac2392470f805f10850636016811300ba0d2419f81cf031a3a642b085ab0c96080c724829b03ce387a0c6c02d00d20ee400081130de2073c01a818d1dca16ac30c840f0c4e080c72c85b30ba638bc77481fd84f6106a0c6c001006a0214016806907f6164490191a3106a063496a8596831b16440c6878d1c6506360168001039e080c2d78ef710c2038c367818d043239fa016c001010a0fd4000802d1d1600d409e8113039e16940fe8eb30b2a105490787d90f5a089412292af04a63ada112c02d1d1604f40fe8eb3082a000401a8595241e1f542d283af00ba1bcc37881cf20aa42b400b85890b96173c3028ebf1c463aec17c82df1ce1000609e8113005a1bcc1a486f1066e073c00085a500d23a2c677822503fa3acc136841504a63adc16b80f30bd1094e37986f10b9216242fd89c283fb044c2fd8618800300b40008cef027a00b47458eaf04a63acc02e8e4d03fa34bc1538e23091203cc6b542a7805a017409e8e8b1d5e094c7598e4d03fa34bc08982a71d6e19dc07983cf0bd311146b542a7805a01747578253087e19f430f41fd8b22212415381fd1d6e10fc6b54253805a3a2c2c8813d022601743ee840f1a5e091401d8417213a1f648d1874f106a02646b581fd087e4b5475b41fda7664322000c13d00ba000412981fd19fe33ac3ee8597199616d486441fd83fa15842cb869103fa15842cb8591027a42748d188350bc216ec0058e328b2f0ee409e805d0de61bc40e787dd0b5616242d985d32192350a2b0c3b90de61bc40e78e991d3a16ac2e9858883fb044c0e781fd1d3216ac20782031c92091470f827b216907f62da813d00ba16441f285e1106a468c84e856108e611c40fe930f0bd1158602e84f709de139c279856084a700041dc813d0226017437983490de20cfc0e78ee51d2a1f742d58d3b0406162472c84171c5e174c774829b03cf09ec59c40018cca1e740008e9501ee35d407c8e59054e34ea000c0011d3a16341298e1f0b76178441b879f1c9216349d78d67277a03cc13881e71a55094e02e859704e2392485a825301f234aa000c0010017017494f4001827a105430b83b90226017437986f1039e1cb42e985890b5e000471d83e508e238aa000c5bb0ba6163437986ef0bca20d48d190b700024ed4005479d8c2e04f4089805d19d6105433e8b628ccb04f43328ceb082a192c30b811300ba1cb633b8b628ccb04f4325861702260174332872d0cee20c42c6864b06920cfc3ce80f3053e359c2cb93af1c3d1e7630b8349066e09b4695841904a62eca396c72d0b5e392473283e508e23952396c047027a192c30b811300ba0cfc37781cf040607ec7248677231210546468bf30c9e31da332c13d0c2e3a5420a8e591d2a192c33b83e51dae19942d784711dd91996089864b00ba0cfc0e78203127a38bc8c4827b17e518162d985c90b96173c75b8ebf1c46181434081cd0e59194602f800a8c9b09c413d859719bd1076912938e8837017c8f0413d805a0174379834909ee1bc41a584ef067e139c37686ef039e) (ReplayFast.packedGroup 6 0x1c844e442038a4213841dc83b70a02114c432854d0976080a432c029002e2084411916d0fd61c844308d49265a04a430b8199014a2142430d31313d920be47088eb08a620bc42cc72111f920be2608d49105e23522ecc39b0bb1213e1aa884d898621262a687f31bbd103e1ce82a0843f103c10f836d1bfe158c36a86cf10921c0a10fc40f072e0a840e0821f06320c742b186cf08ee1e6210fc40f072e0a840e08dff06ce06ec10f8798909313849d0421f8af217f410f831d0cf6197c0394799918a4afc443891f07124de448746518d8a19f2207c65111ba103c23b86cb073a15041dc83b70f3206cc07b83f48f3300a400f922c8ca3158c0cd8651133e12ec421899b0a4a1e642a68821108b45b474b48438a0614044d781ef132921063b6885a9063267c4ba819b0052007c00b81490252046c09b9018905f046c96d48198a0614044e4480d8a4a14a447247d982364e723e0c54d0fe64cd23b6c76d0a991ef61c693788f331e643de87c10362244a3e0c1ef0c320e5c3e088bb054247e445580f18c2e03c23e0d335022a1d943ad83b9076e17ec1fa83f1010a12ec188816e8f7b06c448987ad121d1eee09d93a48f5b0d9c3cfc3970f351e663cc81b1122d1e761b3879b86320eb23ccc4530f1b06c448e43cf879e26523bfc85b07fe036c22992908e9f1414280889e8e8f18d4996472d86ee18dc38046eb86ee4af20f7c51903dd1b9674d847fa5da11fa348c923036227e2344c2a1073a1942332c09307e919461dc8029003e0ef429e86bf028e12e2326d313026e38a2320c2a30c3f08cc06d87988c330eec1db851b019210ca302c7bd058d176632f829e8b6b18dc48545af89ce0ce41d645a5872e0a822cbc13520291636299817508be252c98945618a3603240cc44f386f20662277c5191c69139e351837305d512de1dd83b70c82032c8ce44938dda05dc28e917888df0c6c0f282ec883b1874445441b822e4e02207c56313510f3e229899a869702141fb43458ed6115a0f7c3bb076e4d3a048c0910b0e15fc2b883b90b060edc1f9809303dd0cfe29b84ae85af14548ea42a78a6e12c2152c71b135d0a161c9921284fb14dc2a9425593521c7c5064253826a04ec475424586d246da112c3172705087e2b8801703ce3dc41b381fe840f15fc2bc85710b06081a10cca0d0e36281a104c36d1ee1080e2fd83f083fb144c9b341e786d23dc20e6c367275906c61dc83b7273d06363b2880108f906064eb8453138504f62a880e38dde14e48bc40a78a72181a021c043014d02de2c88035241e48948b1409d8c12183414f40958ad615d43234069822e28c202ec0610066060201ec81d016a0662016c59b049a232c85e400b8a2a3b8a000c4f309de1bc4379805d00020edc3a485b1276e002c01e8ec100d239d49808e51050a3b1404a85db245217647538fc11da612bc0164095812a0f840b28cf2812b389c9df82f910863b4c2e88ecc80d300f40058ec100ba000474985b105be099476784751b59016e36084ae807b0d14005805d00024edc01e85d91da61bcc1db86f10b6248a476685cf0e921bbc38593011f822e0201ec00b007a1b5c762403d801601740008e9305be3b3c71385b104ca36b42c7878d107649641f583dd19e64efc969400b80b6177c01e805d00021d2412293b70b620edc37986f109de1bbc27983e126020fac00592290bb23f042578b8116da2dcc03480950c9e42d204aceb71e0e122c76f40699c9a39a42458e5480170004980803d07c2016c2ef93b700ba1d241a4833f00160a6c2ee8fc10d561b0437286ed0dde2e045bf8b6d16822dcc28485310c9e0e3c22f8eb7198a1c3421e87c080170004980803d07d60f8400593b700ba1d2427786ef09e6174425780691db63b8431c8b730d662e02034c4ef000216c401e83e107d613cc9db85d1095e4c0402d85df001601743a4809500d24c3c13286de812b13bc000803d07c20fac27984af2602016c2ef800b00ba1d2423a8255012901a66d48dbd00d2371204acebb1dee3c24034c6390059016e01e800100ba16c41f683eb1dae016c8f682651dda11d46db405b807a00041f6805d1cb20fac76b805b1d5e4edc2d88749076e1bcc37884ef09e639ec0348e2f245217647748eef095e11042458c931f824c02034c2f910b23bbc2e88ee880b70f84000403d800216c402e803d00b609940348095013a00049db85b31d5e36a42e485cf0062393475b81fd1c450256034805d000216c402d82651d260b7c01e93b70b661d2412283b70de61bc404a8ebb1b52163c0188e4d031a1794711883724521e7c75b82a5170e09c499e8d6a812b073c00085b1040601a402d8095000201a40e785b1040613bc1db84e70de613dc1a5868901c501a602e8001007a1d2412293b719de01a42e98ce319f6340c32690b480b700f400085b1076e1bcc27b834b09de139c0e7805b19de339c101868919be0be4685405b807a01740008749048a4edc2d883b70de61bc402d85cf0bb648a47578e4d1ce23adc05b91de80b700f402e80010e9209149db805b013a3abc7268e230b92017c10f8eb680b700f40058001276e16cc02e813d0fba016c6978e4d1ce2388c017841b05f209ec75f85d11d6d016e00093b70b6601743a482450b6201541db86f309ee0d2c27784e7039e1a242e9805b0362))) (q (ReplayFast.packedGroup 6 0x38e46386910122080c01284930549007e048813d0afe15c40898177092618648bc80e301ea007c0d841138122231c3488203004a07240bc91790dda0a92071c13d0225024609e821904aa02442a8854f0cfe038a12ac80d043300a400b82190122070c2a8854f024a095408b88b484ab0ee412a84b722f2369c2488daa896f0ee46d68da9092311044eb4255827a36fc6e091788433009412a869083fb0e648b241818a721c42012c025037607f40e3869111ea14a40c088ab141a130c3b68d62830307f40e386910a0a070445a402583fa00940e38691030212dc10c4433872e21221dec39323110eee0638266843f0d7c6ef4219843e08621dbc39109e90cf62fd86e084270db47734207872e1c4a012c1fd129a009410981fd040d084e05281c70d220ee41db81c103fa22d428293290ec245b407c83f307ea275c09e81bb01ea23d442d896907260a7c36b9386840f0eec1db84330c8a10d2012c5710772005c1db833d04260fd40128005012607ea012c57f0ae207f4323833d002e0094103932d01a60ef47d589c3129a02bc45a43bd827a081c2bf857103fa191c9a084e123ea4cb419e83b70772084c1f884bb038e1a44506894d0a4e095c443420783fa071c103421383fa071c10381c70d220cf40fe84910c02087c1dc857f0ae2191c09e83bd2682194c27086c5095e247c25e91550426455a103c2070d2112460fe81c70d221244103c21f040d12462bf85710c8e1b44329433d838e1a440c081fd8bf604f433d411383fa044c76684491add07f609e83b91d6e17a475341b18c9219e209ec1b10d22070c19e88cb027a06c434881fd0c7207bc24892eb0a26185c00180e30b0602442bc89af11fa377c3b0916d098e21822bcc3b70776144c21980a501220d0c3b0916d0af226d44819313098e27ca2bcc0910e3a23741c884f5098e267a248c33d119604f40d8869103fa144c30b800301c607bc44c88bb0e3a230209ec13d067b06c4444413d827a124444f8511067a2722248c13d0a1a143c19e88ba827b04f444c81b10d22232c248865f12b6266c0de88dd10b61dbc3b188c5262a26bc6808578892304f42c188dd136a22640b989950e9e0e4429a86e903621a44048864b0ec21dac8b6886d03461c344cd83ff09be1314248899e8e9f22640d886911196231498a8621135d04f60d88691012204f42c1833d098e1d3c374871d11fa27244f6858d13b51d3e4e789f31206284c4ef86e70b19160e0d881bd0d21007e00f800922f20cdc1a4800104cd0cf60d886910122153c2a888cb003e005c01286ed262a45e40698008827b232c0d886910a72024409e833d00061c5430b86cb0cf915e6432809084a7117c08b84d90f8906c612981b10a4e2384465871f083606ec46588e10362149c129871f0af21c6c2c188fd0ac616be997854c8b07232c47081b10a4e094c38f841b0af20db40e08dcd0ac6160c18c85ae8ac712ec2b145838a9a2084411916d0ec6160c8fe88d48b074cd408d939d1105106e2bc8203054a26542b184bb083635240da88dd0b0620c220dc8990f8225d420d8d57015e24ea2bcc74f0382210a129c1b10e3e238412981c1079d094e0d888e11196080c129889f1b9a045c2bc85838992158a2bcc5790052007c2c1814d0d8626f4359813b203d094e22988a50362238438f83cf0376373446583b90052007c1db81170ac613242fd814704a624641fa491d86321a8c97c4919876e03e47ac8417202d245e094819892272e2498941b19196080c0d88932921f1aac8d748eb93be23044c985250f812396261841a91c3232c10181ef11c224bc38d893291c306c446542a5854a284c39089b4854b1c7c15248cb9baa2034463c4cb0121231644c893b0cce2652455c1c7101919162bf85710c8a191a447c5250a9922260e3869090cb14e4377801f00122192443c8b506be14149bf818890cb15448bc4859821a02940c2484986da0eb2322c5190c89203610f8690866b057c80d421f843e0e741508203043e0e742a0857f0af200a400f814d03661c5c0758668843f007c0148147066a087c10188f5101a26244f3878d89821f62387c5050f811b7636a87388b0f0d549d2433587720ef429e86bf0971087e10f82030a860cd4218cd4903910cd64d48721140d087e1cb879d0406070445a83970f1a0eb41b6857f040615c41b486450382150c2c385790772160c1db821f09c2147c9d0938525de1b2c1f9421f843e0e5c3c683ad06da15c42c186a90afe080c1b48645066a0ccc1a786ef0af245e4218884909761b7469a870f19992126282880d109120663b18dde88630eec1db843103011e361cb82a103820c743c6479986b64e923c6c91f118a221c48783890a0a4de210fc397040615fc2bc83b9076e19a4389821f0d9e1b341f8421f872e080c15081c1002e15e42bf86690e261eb42b883ad06d20db40ff87990c0235b2101c3b90052007c1db85fb07ea080c2a0839d245a03dc0d942038a86087c10183a103911a266ef81171bd1080e30c821f0d12080c1bc878c8407186410f820309261e363c681b510b11e3610f852910321c844ed42038f1a15042908619043e080c347873910b2206640c821f10ca114c10f882f0e4227b2417c4c10eda4c4a101c619105e080c4de93130ede1ffc4328d4912f2046c27f935690cb) (q (ReplayFast.packedGroup 6 0x74c00e81d5027f04fc1a64171919a0daa02bc0570756089c1b54057802a074c00e81d5069a0eb4004817d014a05c40bb8179002a007418e831911862214495890500ae24341af86e7068608cc1c68fd491a303ac14c48cd8c023bea1b5c92b06d622142888367121a06ec0e388c31242209c458c52911232ac43b04883872a0db48c148198d66232a354c4bf0f75165e1578ea482931c7450440458386165c0e181c7037a15cc2c281490d52009c00a8123008a224444a887f116e0e0c2848695101a1c7445388bd1162026e35f8652808b01144b888d11bca1d848b691fd0a6625ea022c14906b63a6c3b087630e7e45b43d787cb10321a5446a89ab11f20e0c1d388f907060d6c0b981d1003a009c0a38135055e47f43e98d852022067c19685330b8a026c02248198ae616140a486a9003a009c0a3901d026a211c46c46c591d624aa0a4c4cb0291165e08b811b11210afe09b887a8293070c15f81490b2e0d6c6ef876122da14542a9852123f9165e0a482bf038e225418a85150236165c2a985210a6e21ec09b88a68b2f12fc13e88a6829305240de887e8293009c00a8123057e06f408a851504fa007401388e7029212fc09d901a86cb17f477d42f790321dba15fc1bd11a2220c4bf82d7131e09ee1c881af8d6620c2077c90301de243477d85fd130d03be07788851df617f445840ef83a60afc0ea8027002a240c091827b022a36741a681d1205a0d6c0b982af003a03bc2cb81af028e405409a813b060223fc17b88e6835f0df40e8902d1b360e641ce81af12de3ee413f82790e560d922cbc597072a0e744d84597803a009c0a39015026a23fc1cb88d881df045401380151206048c13d81d3057e07546ce834d03a240b40e790251b360abc36280ef1d4a165a077c27b004e00544818123022a366c0e7902503a240b40e982bf03aa36741a686c506fa0d6c0b982af23c61a3c38184fd0a2a209c3b0916d10da1ebc17d8d6301de0e541cc81af12ae09fc7dc40ef86fa0744816801d004e051c46c88ed202a0e4c293830101de23322cbc01d004e26ac1ca81470b2e23e2362c37d06b6045415781d3039e1c7438f86c50ec21e943e488270306476c1d384fd014a1a3c126870304ce253a362c71d07420df41ad811502e60abc8b682fb1ac63a6c3b287630f521f2c8ed83a70d1e09cc36287030a2a07241cc89648d8b23e41cc896a85ef1afc822427b804e240c15f801d04f6051c162839523061bb437782c50622263c4c581bf0e36260a162c311062625c213dc027002a240c09182bf03a2074c0ea82c505ee0d341be8311062625c41c98395072e254c468898f026a14d46b190110eea0be443a901304f61c3217bcd8d05ee361a162c3111206045c44842bf802a0074013817902ee240c0918147120e0afc4688891026a045c6c142bf804e00740bc814703a2073c15f8e191bf637446cc8301058a3a1c74286c51df50afe0e881cf12320afc6e382f71be924666c582f71b05241e013801502ee048c442890d022a0c446cc4903802a009c0ea81cf024a0b9a47ec1770dda0de48c148f58a724d2a475c71d1261238629485350a66327246ec71f0e3a27ea46ac98b062a26aa465c2af2121231e18792108c2b188c46391c509c213b48d283330c29231e197833b234a139430a4847861e478a0bec17b02fa00ac4239370918b095433f85c907e123067128db891771b9c28487be916b4c4c455c76f0ec63792424c8490ec122961209246913f1af4331936e91331aac4184889862a21ea406d357101a13d2014c239053246040148266910f147499687390d2249da441c51504f921ee1c188659c52068a23fc11708fd21861b98702909345b442d4843a6b2216a372c50b023a1b92418c1371b5d203640087708edb1f5c3c183f084bf097c131834c8e9f2d6c5c0871d16fd1c1e38184e109d21c548c182c2800f001c93d46dd96f22d6c3908b7e8d3f1d2477c84348d230ddc860921f234a18ac12a467f8c12174c12a4653899617ec36c46458bfa19ea313c5251625186622f8523093117a629492a10a99013e027881d079216b438345898c1602842034017802e2fba2c1c01719c1048600b81208aff005c8cb4579802e46b201fc017007d15c600b896281db005c0764563802e33722a8c01719910d1e00b83468583005c16042c3802e0b0a1e9c01707a5054600b81508553005c154454f802e189a25bc017120d124e00b936c8923005c9ba441b802e4d921e7c01726ed0ee600b869e8173005c05c40e5802e039211dc01704750a9600b9228825b005c0964255802e1622015c0170055086629e86bf0e21080e101900d0886453a101c441088a40020f7c05f272106c68b387ca827b045c0c24113802e02ec96040c1802e030443d40e3823601a2048c4c3097e2dc2012c4c3004900a600b85ab07a5009625f8c62803f03ac1cc91b4802f231c3488091002e080c012899b0e3e277a00bc8c70d2202441018025054a231c34880910a4a00940f7813d012207bc00f84e1118e1a4427f82030052005c38f8e350ac6273c094899308a60c5408d88eb207a1b74827401f918e1a4429280910406007c27e80e3022607bc0d8871f0ac623044e7811708a64dfc8b441b18122044c0f788c70d221494012813d879e106a089c8c7004a1a4404882030549) (ReplayFast.packedGroup 6 0xb020dfc009058506e6004854e82e3002425b41498012124a096c00909210396004841a817300241e7406f80120ee202cc0090171011600480e48057002409640238012095200ec0090055005612f81fa8013008c00484f303a6073c00a805904ce0ddc00e83651215007600481d309e601640228015039e099c1bb802303a201bc11580f7003a0cda037c0090bfa22da02cc015008a008c00481d1039e03e407a822b0bfa00741b54045801213cc0e981cf0775008e3638022804f14dc8d94023808a0024279802303a20a02011c045001213cc1b7806e802b00240e881cf0b020c7402c4009801224440118015004e052449581bd036a21fc442822706ee0dcc2c2890d063e0b14091811520690526004891100461bd439081b91241002601180090d8a0da44958227037e05c2011c02302922444004889b124d0526134857304d22214490887f124e008c44d890502922424151835511860e0c1d081d50ede45b43b187c922d20e9c086830d0af507560a481d5121109a646183830742008c0e981cf11fa0eec4828353038621fc1cd89091a920a8c9cb83a70f9245b40eac85b1235008e49581d51222008c39081c31241008e0ea89111256008c390892083ab24ac0e981cf00120da41348617000607540e381708b0b241448882a311da24222c0c1d3039e4adc004457b8e5e4e5a2b9c6c70045007600e8027128207221b5c5810af615cc2c2836b13e921fe43f8920921716042bd85730b0a242c4fa494b815e347433349478a6e131c3034941a45a0a0a485ca030e42269219bc3371c9d22f62658606837306e401143a9873222f219bc337075226c20f4c1e9121524f694f930492770db401f49398cf6182433e49338bfa011e1168047045124c60408f6c84cb16c413240dd81ba1de2497c50d07fe137a494c37925e12496009800f0299248e7498434923f40fc0a98f288c3312f430c425f8002097a09ec50b02791626338924a868f0cec1a344298852162248cc62d12c10b6e0008df8831f0b6c0c7812686430d7c761425986b2096217ec38705f9085e1908216920f0c44934490386a23a7a47fc59f22bd07ce2cf81f291f30e246b2434786920d1a478c3710ac1226e1bb889a91d7032c69e41d583a607543778397069922f637690ba87770dd41dd406f8b0215cc0e981cf04ce01bc97148b78b0215ec2b985851406269439089f506360112450c30f055e476a44dc63725c505260e881d3029116d61bb85b491070c3c32a436b86d62692397c1d5039e1cba43fc71f12611b1e99280448d8b05e4376888285370d54287818684430454460414987360a6a011c149098e08840a4853710fe00540e78023008a240c1b786c506fe253c30389c501a64ab405783131f2e19541278f6a8d8b01141108903065e052438e82a114120d944984221844205243628045063623ac29b801d004e103c0a386508d8b226c0224651a67e154a110c149008a0c6c35f86c4829322840a4853910fe06f411086510e2a1aac1bf88f11062278a328c32f008a0dfc2888015004e07540e7812505de1a3c47889e3022e2032110c1490a72011400a8027039e0884197836f0e2a194409286c68ca315ec29c8573002a009c0e780a70aa64ab491c81250ca20bb43668b2c8443011429c857b0ae6005401381d5039e240c11085532472049417786d3165908864818015004e07540e786d5044122b617786d505cd1b1e36786c705d922864508044914f117c37248a193d2052443f88a106de089c47c88a725162714287835503a6073c8138188914f22841b781d3039e032c13348a18292253c45389e9003a009c0a6831302762282453c2a3140623d44b548a1a0c6226e18d892a8293226c186814912560d9450141498e3a226c1868a0f12620d940a4489b8af61614361804511360c6c362489b804e0074022814d12060dbc44d89e90e3a27ba44dc89b09e624c244dc6b3027641e243fc8b7115a21fc289871d117a10e629c843890ff226c0de88ff10fe1b9c00e80270e3a22f40a385390aa6138c450858d26a2229a47fc87f0dce131c453858d114122b639088ac91cf14a48fe48cd85460e9a279c4f3119a07440e786d32725089e0bc822691bb04d49d248d98a323bd244ac2a30ca90a6e32f829a89e72334004831b008a237449c897113420d6415788e711b206d444a8173266a1cfc476895704660e1c19686e909e626c2476c1d103a60e6446848e7855e26840cd8175071214a40e491fd0ede1dc43d98d650d561ce44d586e70e36459c4d289b105e6255a46ec009119a0c6c02288e703920c342c0857b0ae6161439c88dd11fe260c4fd894713fe23b4373813513ea17f433d865f12ca0a8c9d348ff83a2073c39088d51405239e466831b008a16042bd857303a216140e784f311ce23544fa48e783a2073c38f8a0911ab17f49c944f383a2007401381cf245a11dc14186cd01ee08aa1d4c71b13550dae38f8a08866f1c8438f8a0e844f1bbc1ce918282fb147427940ef8ce24292004c009065e0ea40e080ee827f3a6c02bc76122da358a004c009027e0c7402b80450dda1bbc495817192621c6c490413f80120cdc1d6405780120cdc3cd4009802a074c00e81d50046015c1b688fd069a000c00486170e0a034a02bc17100ae074c00e81d5075604fa0b8c05702e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35243a3804f0e3e25cc08d8d9f09e5124620f871f0079107e01e86c7013607044d181b511de14d40ba86e9075e0ed41d9871d13fa1ce44fb868f0e8e1b5c24942f99ae605aa0d2c53113a500f63638491013600f420f81a50d220be44f085a513450be617c85030dce0ed41d883b30a7a1afc2d289a72696086423b899912b2192c46d852501b605d48c784508d2327ac2d289ac834b1cbc4f58a050d7e14f404d89fd07620ecc9a5821908ee27644b686910c9623ec29280db08a2471c0d2472f81361b9c39089e1036a23bc440872f111b27dc0ba853d01360ec41d9934b0432274c4b3864b0a66036c1b287f108a1220604d81b511de14f44fb934b054208644e98967065e0cec32592b50c822522401c3b107661494225441f8922026c50086c7007a28440e08721136505460868560807b00f49968151139a18d4505415186f200f40a889bb1a6e27920a8c739265a0de428e8e350dda05dc0a8853d009e20740fc817d08ca477217cc1c1133900f61bc851d0812107c9968739007a282c4f281518d36169c1d783b10d7e086412f8151226644b486f825105f2445a20fc40901360ebc1da83b3265a1ce40968617009e1b5c347847b10061fb420f888113c2214c500488188a62744264935e90a7196c10c46c78922026c45788a911461b1c44b87210e3e22e445f88b30a7a4d2c35f82a1111a11dc19788811a6e227422988868d8f124445486c70b4a22fa363c09b115e1c6c45c88b326e6227427f86e910a605d436348539146026c45784530a4a0ebc1da83b3102613cc3f6811b083e224c30b84548e5f026c281850d137d1b5e04d84ff0a0e26fa279c3af076a0ecc27f854e842f085c183404f86f21474027817d00a602d41e485a912511246279809b092223bc2b3c1b5115d13ce279856709221c7c397456789fe14b43748567075e0ed42af855b076222ac26787fd08fa11ec08d815502a61c6c34c8853106a1b5c2f0887f90fe0f741f083df1e7521fe43f8f3107d23cca43fc3eb07da453236bc3af0abe156c1d885e10dae44b479583e722751b5e1d783b110fe445c36b912e90ff0f941f18f2c8e5f21fc39788c3836a236a397c3a103821cba40ac71f135913ce24884f3117e026c45784ff0a46124444083af076a0ec423b86ab2526202c39d87ff104a11f42a6811b1126205445c83731c62227422988a2902b026c45787210376225a279c4f3102a06d404d88ef0e42070446d4815942223ec04d89fd09fe0ebc1da83b108ee1aac949880b0ffe11f4086811b131a28140e78d41125913ce2798815036a240240ac4ff0a460ebc1da87391a121a3c23d87ff10461534471845311e61d1c46f44f38136280468488ee8923026c1da83b302ea13cc29781370922204439d877703460ca440a84ff116f22bc0e089a291570ed41d986e90a5a1f1233fc3b5076219fa44dd1c70895221e1c681c4910b36e42888d5490ff05cc0ba872f912e1b1e0dd8880899f0ed41d884ce8d8b19e434d81708d230e041c188ce8cff0d9498346758a6a1f122a7d0b908f913ce297849123e24c4a226c6ab1d1909f61aa83151c0a209a0e2c0db0899026e0de84f3038a23cc0e281c31102142c13e83af076a37942bc81170eca12fc40088e90136120a279c1c509e606f447144f3837a13cc0e289010a9e23ea279c1c5076a0ecc0de88f312024c5437485311192070c44081730ae613cc46f45858276240a2bdc5150aa515e61d783b5031b142c08b818d1bc9153e38e827c899f0d94405849884fb071c0e281bd11b5071613e854f038a132c16b84ce84fb071426582d704f911361d883b30a6611340d2427d8706153c0e28515099615e427a827d13e115e62a781c3115622fa2a7c4cb038a14542a985370a6a0e440e1854f0a1615e445445738bf618d433e454f8996070c0e381c50dd205d41da83b30a6a137c3bb87c50ec20e4428a85530a6e13d44ce8de5115113ce2878d550ccd07162bd84cb09e6153c3738175076a0ecc0e285731152142431087610f8a14cc4e845738a5e05d41da83b3097e22ec2b941c58dce145c0e285530a4214e44f889b30a1204dc1c185808a9f13cc2bd86e702ea0ed41d985350a9e04dc28487c50ec218840e188a88a9f14d41c8857b0dce14242c044f3899614dc2a9851709fa138c2bd86e702ea0ed41d9854f09e6137c3bb91fc8a9f14dc2bd86e709960ebc1da85a505421afc1be84b3025e160429989991146379408b87651002120c2a789d48b0305d41da83b309be1ddc0d1457b899615ec4f585370aa6144c28b89c71172045c0e389ad05361d848b68d1713b115fe29a870c8af7071c4d681c3262622ac45c457989ea1dc439d84bf092115ce40584908ae31aac2a7c68f0ca5026e347809a89e714cc29a89dc899f071c4d944b7876a0ec40a0849910221ddc74b4493a4e62052248c3b5076204dc24c44818902133c242441b898e09f21e7c23902e219d473e43b986d23b9a1b5c8271af6232a1b2c3b3076a1efa17ec3570dce0e0c18982fd12bd0cde31c919a858b18dc33c42c38d9a1c52160c23f014509a6075829c8013002449d425f801219fa12ac0091189089e004869083f7002444340c180120302089c00902250486004812083ab00242bf41d3801215e201fc009007d0746004857081db002407641cf8012) (ReplayFast.packedGroup 6 0x45b43cb87b30f92085a37cc38507062c6a363c71d178500f601e8736801b00f40064569807a15a235dc03d0e651a4601e87308cff1c74656467581ee08b21dec13526f50876122923b077a08742e78cc28bc7142434a91608b7b0e640d945798712159e09a8565822e4dea2afc5130871156e1f885d716590c8e18a8b4885130c8c14444f38e423192267cc3b266a2a7225bc71b1541127e38d872118d1125e633871f195d124e94d9334892314cc6484483826a17a220fc71b19550ed630b894a87671dbc3b8872b0f6645d2174c61705d2075c12e43b18a4e114c1ff885b01b6193c948414da2e247f2083c10700fa05321b2c5d1253a115219ec33d0bf619f4847867b0ba206e20e2c3c726c106962eb849e823b097c257409b8bea19f201ec03d013614140b983b50766047437485270f8a1ff426181c4823b069408e803d14220d94403876b0c410d9608e81a514221b9c01e8365022e19d21b2c09b007a15140e241a5834a1d94400809b09860d920d2c11d007a3a6c0d2899108aa38d428c89cd0cce254431b8a0a86cb00f404d81c5822e124a0d2c09b0dd2149c01e809b02e6069408b84f2834b130c04d411d834a026c08e85230a52149436388db0b4a23a208ec497034a0d94248811d06521b9c0d28487038a1a4208ec1a50e12125c1b284910dce1c9443b884b0136133c1d884b711f6108c20f811d11a50ec601e83b113d61dbc2118763090512de04d8565096e3a5c2b3854b0ee6221c39e85bd1005133e04d89d111c6220425b4491807a026c2828173076a0ecc26f8777099e169415088db13320e6c24844cf807a05cc04d850507660ed426f877707623a5c01e809b0a0a05cc20f813b099d0ec68fe88e886cb1c242078477039e1af42fb849f07620d940dd899c86cb00f40b9809b0a0a0d943f887170c9611dc355867f0a96200c44043b18abe156c1d886e70e4a46a441b85e31d59127e8d991e700f60a0a24bc1a5007a026c2828173076a0ec41d989a70b4a279429184970d5604ec24f880b0ec61efc1928dde8acf026c29183b50762228a24bc09b034a269c2d289e50a460ec41d98477040e23cc32584b71d2e27542a5889a89073a6c4c041c585420e6c197840f0d7e00f404d8505084634dc0e2811d1d3612ec3b288010bf646bc24141c5813625f4469895512ee114c0e244238dda38d422a83730d46138c270862f0c461c1c0df83390d1a1c4432d80e4823b026c01e8e9b023a1d944008492875f1b0435d8022834b026c01e84c30af1026e0d2809b0df2268c24b8a010dd200f40b983af076a0ecc38e89fd13ee159c4df850f0f8a1d843f487fd0f36261422a8d570c2e252405784228f3700f4287809b0f362524396868f09051e6e911803c8acf026c24b8a010df2268c4fb871d13fa0694374803d02e60ed41d985190c6a38d437f850b130a1a3c3e285668df3026c24b8a010dd200f40b983b50766274c29886f9137e143c3cd46f98136125c50089d30a621ba401e8173076a0ecc37c89fd0a221e6e26f81bb0eee358c47746f981364dcc4fb4675807a05cc1da83b31109069604d8497034a28022b3c7fd0905125e04d867513c212fc04d856713fa1be44d1839706da1e6c04d867513c200f44c28e9b251e274c3b0849711dd1be604d867513c21be4477852f097e12da37cc09b0ace27f401e84770d721af41bf86f9137e204c2ce81cf01ca259c90f84551292261415188829027026c4fb46f98136159c4fe871708ee00f428c8edd1c6a06fc4c28609240e211a36bc0952539125e29583b507620ecc3f78809093204bc141849701aa1aac59484508ceb1afc29e809b0e2a0cbc1cb839b1346259c33a809b0ace27f43818519137e1c0401e809b0ace27f430b894b12921cb44fb4675813600f435f853d0e2a0e5c4d1856713fa1a3c42386a31309160632b86148acf026c4e98581073a150438a91c50d561afc325856713c1160604d88ef13a6026c33a89a3070600f428886e702e60ed41d985330f7e16043b7885b12ce0e6c04d82a10282278233ac03d0a221b9c0b9809b076a0ecc2d289e10cea23bc29787bf0ede3a5a33ac09b0b4a278438b84770c961aac4e98567807a14443738173076a0ec41d9852b1026159c39e812f1a3611422b3c03d0a221b9c0b983b507620ecc9c64483807a0ebc1da811d090500f604d8893007a159c25f89e08acf224c04d867513fa159c500871d116d159e04d88930cea27f428486e70ace223447746758136224c457803d097614741bc8675097e27842b08e35007e17c436083d707e21be425a46758136224c2b388ef115e26fc36b867513c2211445546758dae224c04d89bf0ace23bc457932d115619d4500872f10a627da33ac175076a0ecc374867491574cb430b87390d1e0ebc1da83b30fd21ff42118483014a04340be45678136224c2b3437586ea031c0cc48a98a7e05240d948a382823a5c8f8849e913b17ec37081d523f1225e35593a09127130c01e48818982274240ad32d07ae1cbe1bc8219007e04b430481fa84ab182412a46c7873a0a844e8449190b6256220fc4bd11d100f601e841f0e361b1c0e0803d083e205401e841f0e3e1242249c3af076a13fc23e44918922043401e841f0a4e1ba436384f302ea230a248c4930922269a249c6c7007a107c29386e9075e)) (q (ReplayFast.packedGroup 6 0x31243d387ff0eb61f4418a835102360e9c24082cf02de0a8c0f8462796162c9428084c3133a189c2a6499d8702208c41587630fa237945158d491a722bcc56a8995862a0d4446644b5896a0e044cc49938bf646ba25ac4c30969263e2fd86d90d42263a25ac4ff0a86264c25a8823132a153225ac7630f4e379451387391a921a3c1448aee889f221c25a899d26b6226c4cf88fd10b6036c1ff87730e7a113c325877d11d9267e630871b18bd267625a9295110e2674150837d09052676150833904321afc94a8aff15fa214c32b898d0986153441187a7133a22ac01185f312d52676347896915ca0d7408d831122ed1f062808a7b18ba130c4bb87c11742355c60c499b8986153225ac4b5071a266627f848293230e3424148f3898617a225ac88715ea140440a935b15fa130c2a68823104a1d8c3ad899915ca264408d804f025a13242fd83d70d8212d41fb812f1c0d2056443853d0d7e0a8419792b30e724cb440a8d490d421a6c39788f3012a031c232c4c908c926666ab8d49258d26562928b0e9327214c09681c8932328744138ae4931f1a6c479498d8a4a14a457b4987862622524bbc50112ed25e633388271721221e44387210e3e261c2078c8f19461404292871f0e42130c4bc81b51559261e443840f0e3e261c5fb8c010a021494261854d10461d8c6f281b514cd261e443871f081e261c63d852509fe130c2a688230ec637940da8a8e930f221c20781b5130d24262a689091055261e280871f1306261c4c5c38115322eec151894b04fa185c22a8c36930f14041c08525130e130c52a854d06a60a8c41587d113130c4c1d349878a4a140442749858a4a14044bd49838e3e260426a85250a8a2a64650872d1aae1a3c3728c36930314044ba897b909e2aaa4bcc54d0fe63792472c97917d5221e0da888711ca317c207871b18c1239644388e517d6103c4bcc71b17d9239644388e5081e23f2472c4c3252a103c292854d10461d8c41087ef10da0ffc29f88d3071e193c386844b0e361aac1e58a8326d611744bc4887836a221c53c8c4d0a0a149447284c30a9a1f044118c170ec6355c10f8b9e91cb314c443c501110e2f8c52c852517d2130c47287c1015e2f446ab8b84910f103c280853f110e25ec53d8a85098614941ff86e9071e193c2a688211046209443687ef0eb61c344af844b0d5603541e5897114d2049c08d831102d604bc70584b9096a0cbc22e84e304a2365c3df497b881e14044ba897b18c22e84293897692f7103c29f84c312f525fe445897d8bf63aaa4bdc3ff0a4a14042a68821104621b43f787630cce2eac1c7864f26d61c34225845d0d560f2c4bcc4c9095d221e540850118ba14944438ba712ef02bc47248878986103c4bb85250a0215343e08821183e36d471a88cf09c6221a4bbc64f18e5221e3f783ff0a4a14fc22583cb0992016a348c691110d25d631b91f892e71b9c34a8311055e046c26d497188aa25be6da86a30c5e188c4b6c0e5075e17b44b5c4c90db125a66da86a5004501460ff8051009a05f24b3d2271c7125564aa867c907f19f433c85ed1d6220fc337496589920cf2241c4c30905258e02483c88bbb0f5c2f885dc92c313241f845dd8d8217724afc525259125762d382ee907f08f441f4465896a12bc178846492b70e1c1b5407780ee46ea4acc50511c9255e0ac908092ab167c75446698682042c11d44b1a53a12c22bbd115045912c62bb866887b70f6c258495387c60f94974495184564eac8de494f92921b8a4a6cc9f0e3632824a4c3f107f225060249316927705ec8e5492da1aa09aa495c1e519f245f2494cac30e362b02493c67b127219ba490c81d07f5246e571871b15c1054e8278f3502a6420248bc3af0dc1244613685ab04cd243615b862c9217140c2808bf492131f441d3490586ba0d6c5414901855e045486248fd98aa1c6c62b48fb98461c6c61048f390a6160401148ef8986046c2a682c70e8220aa476c8ed0e3e1c8465b48ed98e61c6c63848e99502188463848d3950a188463a44e78d46234c27348e387e2237e02483f891b719ec33c85ed0371234e73b91fe80df1604429806e919f1e6c22a43a984720ea2464c35706aa2ab2462c17b1c5922be1878596817f22bc05f801c8afb0fe41f985a3079115de11e826c857315dc15c92548aef15dc2be925491874c041fb48bf8e42322a31fc529160518b631f862d004522be457801c91730bbc36482e6802f1e4c00b48b78db20b8437042d580020b52232c4e308ca245a459c5f10bee008a15cc2b91a5122be11d91c09157118c34640cd804211948a140bd817a0332451c6372301226e580871b15fd224e32f8ce4911b2c9438d8b22910f1f841ea48858e5a1bac364933e8037006c0078128910706fc32d82068207008408192f4910305c433c42898236228210bc381026a085c0cf877322da1aac3cb87c905121c42425c10705310f3e1bb86370e5a487c34d83ce8c2b197c30a934b09c20bcc35e86b91026039476c4845a43e06fa409c1bf26dd0336066801c9007487c11390c103a21af49b747fd8d7207423f8c11b02d51fa60848e1c8f3718f431580228e6f319438f8cac8d0f1a1c32f839b0bfa257438986b903711cce35589028e63216c62c47258a52149458642898c960a2210bc383062604d40cf87730ee2) (q (ReplayFast.packedGroup 6 0x262c2948578931f1dbc447c7630c411a46054804f0b4a1a44447896583762c92447c04f0b4a1a44054888f0a522f340e08aab12bf2244333488f871a169465b83690a5247f409a876f0ec6218c44783190f3a0ce419d81c112b22aaa447cc49104e257a348c691009e169405489510b4a06ec59383870f360c640e08a2b1626114c31087631046223c25d833c8f3706ec1b485a515e61e6c1ae82af06221b9c0b993351f9e1d843b3876503ae0bec3f687a904620b8c13386f7014a21445894691809e02a42d286910efa192c3bf8ca28d2316944a889650d2125661b1937b0686043405282eb1e0209b2480c4b50efd1a4629485a503821a4453b814d09921aac8ca8a408d2314a48fe876f10c61fac3b1838d026a0d8c9bd9335186e114c34848f7811a08aa461c4530e1d1dfe294877e9087114c651469187fe210c32586790c2e1bf423c931a88c32e4c225c4c30fb102a605485270e36013c2258c8b098611845d9898f1ac61f643b78c290ec6352410f8a8a88c306ec58387d9185224740f28b6288971c2406c844a889f1f64535444b809e06ec054871b1612013c63c8e0d0d560af45b240a9809e02a418e84c90c02024c116822f0ed2230a12ac7611d3502a602780a9037609542298b6c84ab113c55f40a9809e0704054870901b3132412a40ab8d4636d422a8319047603942fe86c10db502a6480804f0e360e3c29386e9090e268c4d28a2911ee2c440b983ff08a6193c26189590a9a02ac054882110da1fbc3e2870d110e112c23086b101b21a424d2c52707622a5c2618117273a30d44b2c31912c9268e4d18a29162225fc56949a387622ee454b80570ccd243e29393350ec21d9443687a90e1a0b8c2fd890e93430e3c374925c933b209c5c94995a39e15a24c7c1bb160d262e0dd8b0a92bf070455549518bf647e40ef8926925f0704533490b8c662eb23cdc1c11455184e3098406895f023407d423b86da1a8c22a8d570f3a0c6419c8e1083eb01643cd826d04d608f411d81f500450f6e1ed84ae8bdf17bc33d490595aa199c51548df95a2199c51342558bf647e43be862f21e6095412f88df0791184e309834c920306ec02748ef86264e92451c6e7125d00562d58014910f114c4af42e386b6240216ac2e305a9220e2ba8882910b164c0f043d787160f5a417c8ed23dd20661a889048a930ddc45143cf9aae0f3a105c21b0415151e18793a68907130496d43d7827620620fdc12d03f50e8e297882e842f0a8c13e413387020e0c56f404f910a013c099871f0e42322c4438c8e82672214241804f0266151c2a5871f042e152463d4217809e1c7c099854b0a8e221424184c9042e17ec1eb83a3110e1f6461643a3910a120c4438b0a842f132438f854b160e2fcc646885b01b614f4150877106761d6c1898135042e05b41d182a316c602149d28bb323322a2c98083ba910b013c0998453110a1c7c3908c9f1946221e2fd84c90a7a1afc38886d90dc2214c32b8969063e252404983d923324c044a848858266114c241804f0992151c2a5871f0a922c4c65085fb07ae1f6461b454989921afc4c78b0f062604d443d811702362a546a48c3289071524241804f0e3e1c842078c8e8a93120c29f804f026606d420784c9110e15242a5871f17ee2a3c64685fb022e0f5c8b48127185a1d9418a827d0eb640fc0b582a3025e22145da488787020e145fb4483890604cc229804f102b1c7c390840f1945120e20785010266114c02781b50e3e300465089751315013e027813303e2120c26485fb102a2f8457a8c4d10b61dc43ad854b11fa1afc10c88530dc21b6432b8135061a25a40b5811b182d20560f885fb099226342298af70a96267c35f821910a61b6432b89690c4f1f6460c4485822a4dea241c133009e103c47e840f0697114c4cf406f807a1f9a027c06f06964acc26485fb025a013c9ae42cf8cce2e82037c06f0906315c2938be1071e0d2c62681b50c9e29e428284c90bf60f5c2618117182e049c829933506b61d843b2886d0f52200438686ab0b6e1b8436c830d0d1e1a2416784850b2600cc85f4483826601bc1a584530a7e31845f186e9071e06d453d8173099217ec261811707ae3064093933506b61d8418882af274a40fc17d812f110a08cc5d043d78d4636d422a86d90d820392037c133081e0d2c211898d07ae114c57a8c17098601bc9ce43d7931a2bdc60c84c307ae4e72037c117023629e40378c1687af045c08d8a7b183201be0378738869704cc0f8cc5302df114c62e4133910e04cc0f8872102de242c5708383090505be0f8871f0266221c40a8ae317ee304c29485010986153441188250ec61d6c6f28a67025a352402785ed17be0c5408d816f09920f5c1a541f18266221c5f08ad90a0207c2227c391090507c61c484828267221c227871f0e4204cc0f88c8f164e328c476885b01b61dcc39e895f096b192c3be41f182660e04390899907024a5c59186bf04320a8442983130cae0cec588852509861534411882b0ec61f446f28a29158217f40f88af106a20abc1d388ef0546075c1dd8ad283e325a418d86da82671c7c26184b50c4e04cc27f85290a9a2084411882b22da1d8c3e8885b0702379454c8d491a7230dc4ca8bba826732342808529070225ec261851d0e7217a42a68e350d1e04cc41188251056) (ReplayFast.packedGroup 6 0x364027846126a6088c38f8721191e26d4646422384460364027935311fa11844da8c528a4f149431f446181b2013c9a984610e3e2a3c1aa84c31bca1d848b688e716160e640758e0b025e23ba230c04f26a603641118a7918a623f41e78b9f0986087c3b2875b08c20e640758e0b025e1fc44b88c168927209c60b4461a566088e0dd822301b2169464680d9009e0e4c11185270f3a2c1c2258c28844707040dd804f112603641118a8f09fe073461688270ec245b44738b0a844706ec293804f039a0e4c06c871b0926088c1098ab7009e073406c8461089e224410f444f8986113a249ca8d161204d461584931ce5088e1c9822307722d9240aca1f104e2b9a2cbc99d149103662cb897f01b2013c9a9816f88a605bc38f8ca081b3013c4bf859708a603641cc80eb1c16050c0a288151372261409781b51126152c4e3871f06a627224e3ca7b0bf647e42f784c906be03949d2830d211d26164498ba10e3e2eea40ac893102a267a4c1c40f105d165e06c804f073203ac7058145028606d44bf85970a864d4c4178983134e271c63989851941271e38f852712ee2a024c1d1b500b20ddc8c3802892ff06ec06c44a3895a128c36c47c18f822eac3908bce8f831c7c38d8ba8857b1aac15e459781b2013c1cc80eb1c1604bc0da81bb1126165c3e0898306a61c844bf89c70a4a15144e4c8ef1531271e449850112ee130c2a688250eb61fc453b8db508aa29044e1c84f01c925fe651897f1559260e4e1897715091f0644985010e3e149c4c187c109861534412875b0fe229a46da84550c5e26fe0b8877c8fe30c443f847c19126260c293871f12fe1f024c1c71b0e3e17344bf8c5e8b2f0e640758e0b028a050c0da81bb112614044df859713062eec292832693071c8444982391306016471c8ca3155a45f426185250e1e312a2cbc89317562a1411c8059137238e463a917d11f60c442cb49bf873203ac7058145028604bc0da81bb1126140438f85270e36271c5238ba909861c3c2a68b91104620946da84550ec61d6c3178171137d271e38f823900b226e471c82990b9a45f4100838b11f64cd418882af1b921d824e2c31102d507ae0f5822e938714942938c6083eb17547058143028a07d24dfc1bb12f20dcc0da839901d6382c0fe8341137d07d61bb918703e926fe0978979022e139c186816a9377024c07d49b980b215224d3cbcd0e3e2e9a4d1c5cd0e422ab2427c65d1c950366027935301b214044dc89a312a214a4427871f0986269c2a649a39372268c06c804f1376013c29489bf0e3e1c844da8501098625924dfc04f136a14a428084c3137b0d2c2a649b981b220848b689b911ce25424dcc9a301b2013c4dc89bb936a226a4dcc82122da239a4dac12d0bdf19742f740e981ce03a400e49b386a62f3a4d5c0c70a91268e06c92b292a32bf438f8b249137226c38f8721164d213e28084c302de15322e6ca830e362a12193cbab109e295206cc1c1009e0e4c19385a50f3a03642e68a27164a149c2618aef0e1e243e2298b0e8b9b0e4c3ce85cd0a52112c53945cd87261e742d285cd06da0eb418689ab0a520e444d148cf822e233a2e6c3930a521e742e68c4681b3013c1c9832701b2243c51482131429243e06c804f07261e742d28327121e0db41098ac30a02013c1e789910eca1ea42938951158a25dc2298ae892a3149c02783cf05c61a3c380861712a2222c55c49519596130c461490f87261e742d28b2715e2149c1c58b1108a61c3c25d84b5121d036602783930f3a1694193852901b225442258a7692a314a41c9879d0b4a14044d983cf12a126ce29483930f3a16942e68c4a81b3013c1c9879d0a020e4406c89b1026a130c2f4845314d926c6294844a81b30e44294804f01b20db48db830d134704d426189a281b314a402783930f3a0c9c28080d9112226ba06cc501064e013c1c98529265e0ee406c8b6e935f209c3338b9a935b1d8c4c849a5826a266e1c489a28b5f14a42d7496590861532111c36d236e0e4c11c872d0b6a18dc4b28e7d044619f24c8c8270cce2b124b2c637165523ce29485cd91224cd2193c04f0e3616941938a2b0b4a140454c81350712114c47943278e3616942e6832715aa1e6e30e888b16250c9e0e685a50e36173457993350eca1ea43b387ed0a020da411c82450f360c341938b1305c63f3c1ff84530dee075c813842092a32244360c8270cce2e722e6c529039a1694280932f01560366229899a815730dc054c13507121212027c04f0b4a02a402780d917ee1c6c2938bf517e602ac5e984c303761f6456d40d98152013c36080d9182607042e681bb15bd173653184c30a4e17345c6897708a62ff22e6c5cd0fb22f6a06cc0d90d8302a4360892f98261c6c60846c18152013c360892f12a230540dd891b0a520e2409a937b022a13243488bde8d83013c054871b0d82070453246c1809e02a44a8871b0376246c6b1876f0ec64cd42648bdd0d230c6419e40a989fe013c2d286c101521a4464648cf826a2192360c04f0b4a2694054804f132225922e6ce3509c2138c18c8db50d460db4467879d0d820ce436d84e70b9a12e24c8c9a50152269c4c849ab898614a462489a9822a4e724d3c4531941269602785a50d23036434849a3822e21924c5c4170a991a4634880a9009e169464781c1151e)))) (q (q (ReplayFast.packedGroup 6 0x11fa25acaf9183614a40a686ab05e612d431f43b98156150c1dc87ad03910ee60558543077207222ffc52901510ee602785010bfe10cc18686150c6e148c260879908a61534410916d10820ee450c870f15ad1e6626087ed14422ba409d87988fdb130429187ed136229b2448c13b12b51fb609b899a8c6f275426187250a0218dc2298b0d273a30ba2ffc04f0fda20fc26085230a0217fc229889116222ba41628a20912322445ea89cd273922461c684f50ede1ffc4488a9708fe29b2448c4f50ede1d8c9bc8621186917fe26085230a021534410916d108204ec1dc8ae11432088456b43b98a021304291854d027620943ad88210f5e0e1c1dc8a1b06220abc0b68303010a080450a831d0bfd0ee626085010a4615344118763072e264438783b91565210629191fc8fdb1fb441fc65f0ef91fb6280883f08a6140441f83ff0e4a18dc25d87ed1202297c5eb80a9180d1fb644887670bf61df48fc87ed0cb6185c8948b2c907f325454889c9161a30bc5fc86e706c61d8409a8311055e498a3cdc98d0a022be462c8be50eaf114c420466594fa306c4618c588c7f2be462c877f17c918de3928971139e1532225c13b0d6635a2055c0ab036a02ac02781c1089635244f283b089b7046490b444b815607040278501089613044f287390d1e13a426d89b1184513a6572813b0fe235cc8b944db8982140409b8391076e17a43b884530f6613a2230c5e90ede114c3ff91731831112e63483b115f226d423042238466136a0c4c4c11a0902ae055804f044606ec9b18189089618dc22a8617098214043328a850d6604ec6b4873b104a18fa332c6651756222c6304665933a202c33247558ec21d9440082528ccb1acc09d84f08c6f112c02780ab044606ec9b184c10a0218dc5428a6907ae1ed4402863f8a9a114c53d4637898214044bc87610eca1d8c3ad88230a9a114c31b8c23022a271231bc7af09d30f5c60c444b809e02ac11181bb14fa2e8c333876310464d8c31f85010a8600942a64189a6c614043e085cd076202bc1af84c103121d8c41189bc84a705cc129422381564acc02793190c6e088c11d844b0982234c4828af30eca04ec3ad87f088974c6458d844b187d088e027823b09d2130426f8223143604ec1eb84d98eae1fc2111c4c10dd214040b9899104461d943b5854d1002117c08b84d889bf04dc1db87710e761acc27844d989b2137a11dc1cd0d460c6448e823b260217f437189530cc913a6374812713aa13a45118acd15d60e2c18882af06422aec18e903489d31d5426184e90fb229ba3aac9b1172918de02786372632140441f879b06ce073418c879d06720df43aa8ad5164e28ac571861d015e08cc6c8868f11611d562608501026e47f42f4876f08a61d8c4318bbb0cce2ab43aa85fb23f21a3c49c8e1111fe19223cdc8d315aa2c9c3cd8a2a91a71304280813713c6114c74b876f0ec61b0454c483f995e2f0c550861d137118de38d93190c6e20fc1b3895891630d7c1b392f905d6075c08681850ece1e4412e483f8a021c6c4f68761135e28a453a86b3029918de5e08b19153e13a64588666869746fc33e40ab92ea02ac0da834a88ff1a548b9434b8c6e013c05581bb07624d8c2e684e91846140423f84c10696173463a85430a9a208c3b18db9021a11bc0a7447f8b9a130434788d308be11fa31bc04f015606ec1d89363036a17342608501137a267441144e989820d2c38743b1893e319a162c13b04410ae609d836a815725d405540138e5a1a6c1e78d570dd613a427083770c6e1bb41628e010cfa354c7b3883f0b920cec00982b88157013c28080ab076227a426081c1113631d409b8391069617a24f4c1c118cd0ec6055804f0a860ec40e4804f26320da44f48959898214044ac81cd1dd627b4410854d08a62dba4f6d16d0f5e0edc1eb8af093d313042808b2713d2328a4acc4c10a022564410854d08a62c443be83b70c9627ae3ba88751c8d25668b6886d076e2b84588864f1c8d0ec698c850118ce2a7c6578b1923fa1dbc3b18827187a073460383b1192902ae027871b015625640e089e59136267c09b84c10a02279a4acc1c118d102ae38d931901562792110c311044102ae260871b0a022564055889b133e27a609b89e788a6278a055c4c1039a02ac5158b1311862bca055c4c10a0204dc4f1845301562a624acc4c10e3614044ac889b17da267c09b838d08a617a24acc4c10a020da44f3854d08a62c4c54c8c01015604dc8fe838d0f3a0c643b7833906761d8c431895893cf2084411916d0ec647f43108a2a93cb4c6455085791635278e1c485e8825704ac51349e18d361c444efc65b004527760e789db8c66026a4ecc3a125651a1e3438d3093af114c64949d5822e046c53749cf9042208c8b68763139d274e2298a948e0f0dbc37786a308aa487c3158706938b04ec4e249d1a66a232c1c38a58939f272442d8890825705cc22f8ddf027a045c09549cd97aa045452e49c99522209c61749c786a60d445ce49b99116325a4d6c453192d04ae23e83250255120e08d8482933b1ffc3b184c10a02117c08b813d26d61046208847c90b3130477842ed83ca24ac42c82ec930b3a5c592497f8c9609a24b8cbd70e1e297a448ca23104e2baa31fc45318b111865f283b118b1088e411932f1359036665d8170809f) (ReplayFast.packedGroup 6 0x2b41e0816b02da186423c8061079a17ec92f915889e701bc38f804f0312135426085010a461534411876304a61b0453b831509821404291854d104a1d6c08d8d0489bf2a643338bba84a7013c037818909aa148c12944d58e3e26b438f8aa109aa2f0c64b852512ed135638f8aa10e5a26046ab868f09aa15143728c3e881b0624037871f0a02013c98c840d0a3a4cb439c86eb0c2e1a3c6a484df09e6114c589868f26261dbc3ff9173186d13ce260854d0746208c1948af289bf352498c8501178630fc18a84c3023626d460482a30a9e1f2c3e787ff264620144c58480881b013c98c806f0e3e137c22984e909e62c4c54c840d177513ce5508b1b12be2f0a274c9750311137e027931900de1c7c28084df09d213041d1854d0fe62412274d319154225dc5e144df809e4c640c4806f04a71c7c4c0418984a606d426f825300de1c8402784e908a62c44027806f0e42137c12984e908a6062464a931322da1f24279883f17fd13ce5dc84db8626153a1dcd16f0a9d0626229872107722c442a5845307064c4c09b87710eb61cec41886190b860c4c26d818889d3140427484f30a4613041d1854d15a6208441588090fa20c4c2a78ae105e61aac2d7c13b1ad1153e1a98381119913ce5e0883f1632301c64a82a306a60e0c42d916d0f922622274c3b90a02148c260854d104a1d6c1d1813b09821fc457882a915810ee61dc8b1889bf01bc02782530e3e1c8465784df036a2c9a26fc7210e3e140442183a289b7136c0b6425380de1c84280804f04a627642ce84df0a4613040e789db254a13a45298a65152e0a8c1c0845306262422274c4c10a461404274854d08a62ffc5dc837f130d13a641187630536199c4d7810d1a822cd226fc59d153e301c1c0831313ba22545e0440d8cce4a6c98943b98d0e301c3be8c950c961dfa129c7210e3e32bc38f83a11346130429187210a0237943b1882312c904ae18987ba80df01bc0da80aa80df0ee4095806f0a02013c5408c65174e148c260825287730ee409580ab00de013c5408c650a461304206839d0e0e307c0f8870e881b130429181730a0231cc374845f022e2674411854d0eaa04f420b840d0a9d094e33387631046094a1dcc0ab025601bc2a1882f08ee1aac02784b5059f04ec4748761101213c2162c88b192504ae0dd80ab80de02ac0e08afd00de02ac0e0804f02563192129c1f10a9904ae09b84c10a020e240f885e8815702ac037854304a60724027812b077214a416291fd0ede1d8c1c482cf1c6a138444b883088c30c3421943b9809e118429483b888c31184095cb17121e130429185010a9a208441187630ffe04aa230c4df072e1404274870708c113a609b84c113c5137e28084c313ae16ba129c06f0156094c95944b589e6319a241c8df0ec6208c487854c858b130428084b484a7013c12984c10f5a120c5138b23058a2bba241c4c10a0204dc4f184618a4647f43b78763059f114c28089d3104e30ca129c397162e1e74473929b099d02ae03782530156070463940ab809e01bc0558253059e1ce4347851d0a0207044a883b71c6a1dbc60f83298ffe45ca176c48315dd0b3e0e0873684a7013c03784c3263214041768461059e137c5928aab179a199c3b0876522da200427a832904a5137e28086e909be289c3aa88de859f1404167854d10461d8c48284b5826e278a167c501059e126e09b83910bd1118698c83b9977e2a744eb897685db013c03780ab09864c6428083b905da2c94513845f133a04ec359880b09350bb6037804f0a0202ac1dc813709864c642058aab130a045c94783890ede21944068c490ec60c3434782ed1701107e08a8e24881704dc1c886b31bd90ee62619319162e32b454e8391022e239c3ec813510ca1dbc61d830d0ec61a8c1768b72859f1404513899d251902ae02780ab00f10976555871b155102ae4468137098214044f3894c80f3107c656406f80de02ac03c8d09037611dc35587170cae1674280804f08462114261825d0a460b3c229854d1042208c3d7876312f229a409d89d0859f2f8c53d88911831097662c85250cc901e603781b5015601bc38b8657009e11dc0d281bb08022cec203812f037e17cc2ce80790d5615040bc86ef0a02150c4ee83b90a46130420584610a9a114c5f18a7b18be2e8416780af06be187411987670f2209745aa81d7063608a2230c8211012126c22e841d8a3e13ea167c2cf14f5100623b87170cae06fc2f9840088171c5c32b859d08ee0e740bc86ef009e0dec2058b3b0d164bd2205c4770e2e195c0df85f3009e0694200c28301ee1f0c33e43b994fa31645d1841d18cd04461b48dfe80df02ac2308423009e02ac1dc84b50296070409d84c10a4614040378aff15ee1b9c1ff84530a9a20846ee934c80df13040e0838900de1aac6f6406f8a0213041c485e90bf6114c62f89971d2e1dc439d875b0ede1ffc0ba852308be37b430c88bb0d6a1004205847b00de1a3c82e406f82d605b4018811100c201bc91841218242066225ac83f0382150c012879a88c3013c05583b9038212d431b81c1027613042808581265a1ce4317868f025a06fc274865b0e260df423084f48c6f070409d84c10a46140431b84c10a02279c4d88c188c6f2bdc5728aff08a6153431b88228f3320246b4463f871a13d43b786378ffe)) (q (ReplayFast.packedGroup 6 0x1d9c3c887610f5e02bc1a9828908ee0dfc65286ab062604ec18388cb18822de4351831b05d1165e5e28aa30cce1d8c3e5876122da2c741c184f5194a0a246b18cb285134d4c26d8c0a812b02540da8b1c812b14741c180951966358c3b787391c6a1e9c3478289188102562048d49265a1ce462080950e5e1a3c283811b101a32922b1c4bf2749155e3e4854b89ae2ac22a2c31522f60f32195c4f51a2e3242028c3790a3a4cc402842e9855a0cac1b982e90e0100ae2c082f3269613840154527954e167451243b5876a1152279c3ff099d0ee61dc885a89d3143c05793290eca1ea439f830f055e0b1c75c865489bf0e6c40184e1268e1c54330884489ab2e940578a7e899f14ac9a644938cbe0bcc35e8ccc868b05cc911845f0689090e008824288c327ac74b44538eee228a227c2810ea224da20fc4cb0dc1102e72181b187020c3c15781b10a9d0d9638b847702f21a9c2b18364856f08e41028293056e01620f4c3770c7a07a2200c92d068225720c0c6bf03010bb60098253084601bc009818904a634240db85271a7218541768ae7182e2e4c5e983c1a3fa0c4c1dc42ed80de06dc0c4801304a6342402782ed098204ec30a8d39062226c457a8adb1592153c3ae87f0864f046c43d42ed9a122c146a489b11849094e0c481b509fe01bc0db8253083e013c1768523081647f48b688210ee21cec3b7813b029613042a681750a46117c30c832718aa31e4189843d0f7e2d9418d8dd2864f1c8445d843d1899094e03781b70816013c17685230f1906de0e08189802601bc02781b7031231fc2608a8b04a6114c1ce84770d56137c28284c102760ca460b8707173e13c4737821e84a722fc6294189836e004c037804f03122a1c53c85230e422a342118615078229ac52d844f1492287c151813b0e6611da0c4c01308a6094c0278453002611dc0d2859d0a0a06dc03782ed0982073c2308329083e124c0c4872116c9062603781b70a0a013c17684c10026114c23b81a508c20ca420f840103120c9a249c5f3063607b46b64461825e1002229c1b72565107e6158721182d102e584872115e90bb66408721189d06de0db801300de013c0dd84ff0816148c26087ad05da04ec08b832915ce0e24230886488172a1c5828529098611844d28b04836f06ec00983970f3a013c0378013036e130429192ab02760bb41948c2b15ce0e8e1c4856486530c4420f8826836f0e5c3ce81b6864f073c6a08b5285db113c50f41b799022a1c58285ff1849004e0378013036e323213dc35b06224e920dbc01300de06dc38f8c52836f06ec009806f009e31fc13d8b0682db0edc056d29b043d004e27f80ad00de0bb4009851d06f21c0c347804f190605b40db8e3518ae30b408d9173100e1d04450416d80260bb428e83790e061a3c027806f015a320c585816d18ae4c4c71a876f065230b2176c06f015a323c3908c5702db070400940ad802605b46a48013036a004c0b6851d06f21c0c347806f015a13042058ae722e60f5c3db8806815b1c7c009806f009e02b20b6c71f002601bc0e088fc815b07046274013802601bc027871f1906133c547401389fe02b4291801300de05b40dd88fd18ae29e46ab8b9f043e04ec35982218f321d820c4c92523fd05b6056801300de06ec62b8c1701fe05b20b7c23f003905b62498a78815b004c037804f0376313a009c4ff00de004c0568af5161608ec38d8b08815b004c05684c100de04dc0b6823b08be315c1c486b30aad05b6056804f263201bc0b68c8f23fa1dbc3b18621151d05b61db871b0eea21d4723864b0c8a2d92009c0ad00de004c585881515ce03fe3b087af07ad004e027931900de113c03780ad01fe13040279319002626a46164013876e1dbc3b18013043e165a07fc0ff151e1c6c54640ff826e130407f8c8f044230b207fc3910e364de461540ad809e4c640378c83150e2c1438d8c810986045c473939d0ede30943b18d57043e2eba037c0ff036a03fc027806f015a1c84280816d02de1ce46a4868f0312114c48789b1186506261d182ec82df01bc056804f01fe1c840b68501164613a41d1416d99562c5c6a489b1187503fe027806f015a05bc0c4839d0e2e11dc35583270a46130426a84f30e0e115495d8609037e16ac2a28de5062604ec6b488110ebe1edc0b680ff010a08041158a3c8a8b148c3b088090b5d13ce26087211552137e09d84de89d3114c64f44df86aa23ba26ac4c10a4611dc3558501099e29cc09d87d30f6a20144e9854c899f0d54095c4c102550c9e027806f015a05bc0c484770d561c5c325839d0e4232ac54e835506fe0c4c193870708aa130c95d86090d12191c0428b73063624fa193ca9d0a02133c61d876106d61fbc097828301aa221c649418993b201ba0b7c71f0742150c39b882f098205bc28e8e3518920c5408d864d036a25420b7c52307421c7c280816f12f502b60c480ad064e11e6096840d8cb61df21e6c31506a20e9a193c0ad03120c9c03743c18b021bac396921f108a13844f0432787424acc129c1cf0be618bc33e40ad815a06d420640ad89d202b4229804f00de062426a84c10e3e137c54c87650eb6045c1898d04815b013c037818909aa1304291871f074214042a688211046209440487630fd61d6c12984df09e61a8c22a83270c2e214498d83130276) (q (ReplayFast.packedGroup 6 0x144072897518810396028897501ca0dfc028812d163a04e43358cb318161ba41a88377190a3264551850f055e14c41ff864f02e6045441387610eca487c17d87c50f52049c11882e308d63764825413986ee1bb41ce854108ee2114315823d246603d4136412da11a039602881b5018e05f408687390d1e2c740728bfb114214cc55887a481cb0c541a882af114204d43d2854b24c50256049822c80a3025402883731a6e014404a823b01ca014404a8ba508aa35242118a4f179237943b0880903b225bc5de40e580a2025411d812d012a01446a48455027203946288a891bca0c4c3b0876310121f2c0ec854f18fa2fc46da80eb13862d82072c139025a061c057835f00a238d427e811703161d8440481d9012a014422a862f0c461a8c0df809500a238d427084550c2e0dcc6a48c631296300c5b880eb07320c6c42781b309ce0ad407241d98a5a112a0c3c13900a2352453f809500a2352409684550c5e188c3518187153606fe6da896c830f0c4c29686b3027635a4408873b0fa21edc439854f1abe391c530820112fd04e62188050825b02540288e3509fa115430b84231a921a8c6448aa7015e0d7c08b818b0ec21d9c8b68791027206ec637825b0626303c5be80eb07320c6c2fe812d0dc612ec9d2413988462c8447091fc825b04bc09d8e0b195104a628c86350dfe1a6c69b832f1dba16040df8dfd0045014604a805103764dcc0968b97159e2ec418882af026a0e242838129149e0dac13d8e810d5612ec4c9412d80a206ec094812d027229c45768597188904e604a8051037604a4096937306da061c09c81d9043e1d848b68d6315ba3bac55e41d986da29847758a3a830f2a9c5908c89026a0e24947850719520dac15e8b7c825b0db47b884330b4a0c340c38a7106be04b20c3ca3b157a4a3c5b84139855e0d641c586e9241208cc4d0832d0ede1cfc6b1821f144904c607c892082530704028c129172e01445278ba502e60abc1bf831506a202542858e9b0ec21ebc0e4818717921ba412482fb177a08c409880eb07320a647298e0a82632e5c1a88a4f1d361d840b9837f055e1ba417d87af062a142c13e88470d261a5c3478e91128a2cc45c585fd046e08d41398303060a04c409c86ab0d621b642b484bb0d7600cc3444187881e11dc5de86ab057104a6028809502523074538831306a6045c10f87610eca1d8c8b6875b0f96153c5ec8615169631146b18aed01d60e640968e0b025e4e940b384bb010a47e48cc881d01f504b661c921b0f7504a604a812d00a229fc08a8173055e0c4409483590dea049c74d8e911d021d840ec868f030e090c637838b06420bec119824b0e522f9c7ae887d01d603e43a58fb722c63c3a121c40f0592316c6318c510a560d120c3c6e91b2631bc12781cf0c5e36ea096c09500a204a418a83590dea049c08d837f055e04b40b981870546090c075821f0ec21d943d482c703b2091c12682fb1a261ba46a880f90e46334c43e874b22c5090e1ac8e910642093c3748dbb181e18bc0e7412d812a014409482af06fe046c093831503360d641218a610b5e03ac1cc852715121ba4283812d063e17f41248a9b1c1604bc16582690f4e1fac08188a1058e13746d98d4d0d1e093c12684a308423f7c6d242698eb21ec40b58167060e0c0c25d80850d56080436c826923f20fe4350869b04bd0b2e157837f062a0e9c2a289030f9a1a3c355875b1d7a1b62124c3d7027612fc26c412d862a049c08d83591b2e40d451d85fd025a0934124860484870d6411982a30a9e363c3e5412d8236049c7af80f9069504a602881c882070d643d393390e55014604a8747025a1ce43478051174a2e5c5d88351062a0abc08d850705961e943d5916d0f8e45cc5de81b510a62b3c6b18bc880a302544da81b5012a04b40288c1d17b22bb4189854f026a1f248b692851ce6214c6224051812a04b42f6932d0c461ce402883790a3a05dc3768479073e040c0cc80f90cf604a49d58b58825304b42f6831508164eac18f410381ae040c1a682430251102e2e5840b1579172e11785ff045100ae32f802b05e6172c33d440b82ea2d64104840b167d18de6b18e89114117fe3a8867a8b5f146431a8edd0d8a1bfa104c2a3167d02561048cb3178a025463581c103762a8c58e8597815a358a104cb79012a082463544e9855e2d2a248c39102821acc91b8e468593146423b8edd0dfe18a40df4095812a32145e2849105922c7428c84e9062606d45518cb3070a1ba42bac2af0642061a164c491012a321428c8bc5196614d40ba83850dd20d4c18991fd1c6a1dbc8b68c410f4e1f2415783cd0e56091c16489070d1e47da0c3c37f06a60e9c0c387ca892302546428289178a302c04a8c850a3215d42488b1d036a2a8c2a787cb0ec6087a248c519092215d618784e99c6a3102248cd0d0a9d061e0b9818684b30dcc7184187822a0abc0c34257837e1b6a0c3c7a70ec6061c0c182c70596134c12b824b04b10ba6297849085130e6c76e8289007e0cc417481d1114a008a174c69b23d10a262ba8663102502562048bc506a602545518667015e1d843b387630f5e1e443e58597051232cc37483850626153c5bc8c0b01d60e642748c410d4638d422a831b09c2027417481b30c8e04bc73c925089d305cc1a9811509d10a2633387630f96) (ReplayFast.packedGroup 6 0x19ea12cc2e504b20a1e38f87211b6a356c1c683cf0f82328c11982a301b6216c30f87730c961e5c14382010bf6177405c867284b3356c210899f10b61dbc43187c1046613fc28d837102ee0e340ba85430ac2032421986e706c21cac26485fb055a0d846ad839f04b20c847808436886731d470684c90bf61aac45b44219b6a214c10c80b90817195c04d802288070e540618d5b08062be43908b188807356c44d83cf89920dca1e2c33b065e4ad2172c0c906e2158431c92b5121609ac11e89b7099217ec17283af0dbd0ea633785c90cf90e5605580c3072a3194390823519550e5602782bd09de0a841be8365072a1c841d18aa90a52130c18988ce874714a42618313026a1704432916d021a1f2466d854f17950e5615e84ef06ca14a4150837d18e20e542b38a80872b13bc1b282bd05421afc29484ef06fa0cbc2a184c3026a15840868865061a1b74264919286cb2bf43908b2284ef2bf41518ad0846f10f430c40ab818608dc56b852904ee02ac5ee871b17be16945eb813703820e8c52b40ab815608dc13b937317b502ae13b83a1046e030c0558bd284ef08dc5e8871f0e422f6c5ef8bdd048f04a41764237848e030c11b83650f5a1c6c29481c10f3a299c1be8566846f091c061827706ca06dc11a87ad182a0d9c09a8e730ede1d8c0e0879d06764ad411b4365846a0c641b38dff123509de11a87ad125d091e0618247002613bc13b88e4848f091c2a183650e4207242118ae106ca0c4c09a852905da0dc4261815110f50d962a181c915b2239c3b8873b0ede0e2409a842317d6140c373852902ea0d9426185e9072a2f9422f86190f7e10f45f143959b6a214c10c80b90cae4e6c1e28022848f2fa411a824686e71afc42982190bf6195c4b486d884e718e48fc423794ca087c5c740c3818608dc13981bb17d10d960378be084e709cc0dd823701862f445f6801309de1c6c5f54237837608da1a5c06f185108de11b80c3183e030c11b834b00de305a1a5c269037608dc0618c1f037608dc061801311f618d47008b44868b312438d8c46808f08a4023923486572d4438d8b4e860b29dc38d8a74859f2e6c38d8b9c859b132448b423b899222720d2c1a51ab21c6211bc237018608ea15bc441093908ee0da8189056e277411d42cb8bea33f215bc1bb056e06d42a18273130612d423b86ab059d08861108dde859309a40c442bd91da146415e4237818608dc0dd8013036a13bc2e64237818608dc1648525037623b42a1801304b64bac165838f0e36193c2fd8ddf0ec221b438686ab020a319c26483050dc10b2e0dd88ed0a0a05cc2a18c750dce0b2c2fd8ddf0ec21dac43582cd093e1324190868f12fa1bf2190c6e3060b0c6c0a742cd9012133c21e813b0c310b2e292850510990b260dd899e84b313dc201424b843e2f3a095c3950f39030e061812b0e42092c0378c2a825709641ce80c3059206d4718834f025229cc150812b18750b2612c80c30e4209a462342b98e8e312a12cc01301861c7c3908c49189618d47008b50818709b406182b90592096412342c984d20ae215ece3511d90ae627782778e3e1c8460a423b81960dbc23b87170ba212c2061c23b04ee030c13b82b788460dcc35187010e2e38c436b427b8a3e119a13bc26d04ee09cc065839d0742150c38b847719da17443168d4f0db909de13983a10a8606d49528721130632ac0958aa884eb0a8c528427384d209b60da818884d3073c2f986310cf908ee11b83a1047623b4129825b86de18e495a93a30cfa08f42f6866e84770e8438f87c104761c7c1d0825b036a268a12dc2a3070237943b187cb1311095618d81ed00e5092e0c48d090025091e3908c10848b1c7c3908c4a84871c84623423b86ae26ca11bc4ef002508d63518e350e72083628c818883eb05d409a83b3033e09e413a933283d318e470041bf819618e449188ea834f49448c6418b8706244a0c3c2af070e459c21d413f871a069a09cccd1262d0146047808b0039013602883090099041e080922a820b07644078e468187355c1b2404d809a01440618d5716f1030e02680510d460c6c237881712560acc06380c3024903962e88022809b0134072839304262d2c072804d00a206ec122830d0726084c11c81c114762af41578ec704a90396028804d038206ec4ba81271882046c072866b19660414530813f15b904169048aa306b62c741c582af06221ba409a85351ac605341d9870b2075039608d9209086616940f38397061a052c72b820d15463614809901106b60abc0728bf115ba300c287838926f1039672b827707660cac55e404d80a2039411c804d183a31440828a7f0a1e0f3c26f8c6f020e0c44157813903fa0e6432582991e4207d4631413994fe2bec84a8d62820f29fc06a80eb15f642543d0410580a208e40da80c702fa0eec57d810d03ae0c4415784df18de358c3b787390f4e1a3c166404d80a2039408289ab039215242da804d04720ddc0bc81fd01d60e641d486590532259c15b81e905490416082805101ca137c11c81c902f207f4075839907520a642ea81f5020e06cc2708226820b03941898c4100a20ddc06391810c5608e41dd81d702fa043428e81b502ee1bb41a882af058e1e948b687390f020084082840709f614848fe8b1c81cb01444ba80e518d504b6234845681cb))))) (q (q (q (ReplayFast.packedGroup 6 0x26c460f42bf907e03c615f80f107af004c0e082bd0e8e0f5c38d802918450f5e0148c20857b0af460f40f18382114c47683d701e247e2229c013019213040da81c10a461d1c0be8951021a4e721ebc2bf036a070444d8c75076e1dc43d983d6857f004c01482bf05731c8438f82b927110afe00980c9036a070418a845300261304291874702fa254408682be88a70c542608523113604dc19341bf8c7238040df438b87160e1c5f643a98c720ea49d1444b8982126a223c50908fd0876338821c87a70e0c1e942e98a520ba221dc56b110510c60558bd8812b0aec04a425985760962037c40900dd0ece1c383b288470d744b940cd82f60332004c36d00123b7438286290be20b321e9c391071a2fb2172c65f05e61ae417242cb8e622f920a8c65f19ae05442cf8812856f10bc07d427784ee2b7a143d069221212348814275a10a455c246914a84a715ac165423584ea298a0cec4bd162d05a62fc893e82a3197c33c40e7833a111c24c40bb87361c1a014c0e705da130c0738d5b00520aec04a81cd017623c40868235113605a40a887210e3e0e0c143825282a30aec04a8029039a23c408682351ab6226c0b483b109fe0e240a841699b6a14a40e68d5b0a860e2409a88e710ca1dc4186875b029e05a42fe808505ca19f4116893f07a5094e6ad8235195d08de39d82b6846b0e6c32f8ced05c9039e11a8253046a00a415d80950176039c1fe88ed11e24d4c08684230e4212d462e81a588be04dc294817511ce06943b7877111761cec11b4423898631c46558405862619321fec1c10175039e0e0836481770aec04a8029039a4aca051c23f01ce101405d80a284db148c39241a587122662014c1a50576025401482bb012a06941cc80130e0e094a0d2c26d0576025407581a507fa108c15d80950a8606942ce84ef0376053a1fec0eb1b6a044c17280c50cba03ec05c8e6a834b06d427781bb01d60e642a182bd13060a0c38b8ced0862074449285f723fe35040758283036a24948ff81a5073238f41fe9298886f268c38f85cc8867267c390871f194510c635281d10e2d0cd6980833488470c6c2fe8093045a4df41908e0081371a7404d43fd8e920fd407c869e822703ac1cc8e0b028a050c4548113049507ae04681ea87b74b4467843a3822e2a5219ac05305dd0c863008093128626ea06cc39902f208e449a836f01b2007a04dc5ef0172026c440416f82de38e2120c241053d0a2e8408495228909ce1a0884a805303ac1cc817904720dbc00f80cb197600a20d2c07f0349092e11f91c08233114c09f40d18ade15ac361409584b2034406180ab04e61e741be828b09ea1dbc4318763067208d412981c102321eb418c8367012a13fc3be91f90c96185c708868f08c2092c37e83631481025618c8094851709cc3d68235063224a404ac5fd0cf6249c2ea809484e71eb411a888d038209744a68137071a130428285e909ea1dc439d876f0ec604dc30c86210882118465b416b866a3c7208cc3670f3a0cec95a40d181a2096405580c30232150c0e4838102d60bb4478810d050d05ae39082ed1ab6130409d831302d6161c514416b9ab623c4139810d15a605ac12bc75d0a9d04662a181c90232095c176428789fe054627a87710eb61dbc3ff88310d56054212bc37109fe0e3427a87710eb61dbc3ff88310d561584086815190b24d5c186868f0bf61b6a08cc2ed023209cc56341198a860724119845f05da356c1c3813b15fe140c2608523023215340a887951016126457b844108860a2c55a820106364f120a8c2ed06e2356c44d8aff0a061ffc2b0810d26ae1a3c55a85fd06363804312863104ad04661b88d5b15fe140c46b840909822084411882510121ffc431875b09e21aac35786b50bf6046434786db061a05440b5411986c2117c9ab847b0dfa04642ca920f0c362652068c2590156030c190828701a10e7e049832d8c0208ba068c25306ca0e3427a876f0ec60344390832d1bca2aa2196c72106ca0e341d140d186ca13d43b785430982094c0e487ff06ca05d429180d10a36336c27f810d18e2117c45d847d07fa4c82190c2590156030c14392b306ca0e341b8825306421c841d1432184a604dc260838d09ea1dd40ba85230ac204344328c71174e1b9c1b0883104660bd419642878186150c218425984b20c84143879d078a0bb21cacb190e362c6a143c321050e096405580c3072a0e7c1ed8529071a1eb420185671782108605688e6880712dc54f43db872a2c6438d87ad16350e7e0e08258872b4dcc176432184b20a1c11a836719561c6c3cf8cac850f096414383210729092e1258aac872b02ac02781c10b4a19ac1ca86f5129a09744c7885a872b0c646da84ef129a2aa442d876f0ec632dc706821f09921aac5e586e1123222ca143c25901860a1c190c04f063208ea172c6790cf617b405c4287809e13bc2d2888c84b3096403780c301560e5412c828705ca0c843908c808643108c38f8c8285cb2be4627890118b10a1e12c804e84b71da41ed4259872a02ac201825909de096c3908c9510b645b43e484ef04e6136c5e0425b89de319c62c885b0ede1d8c12d862114f9096e0648b570bf60c6c04982e501f5096620183950156030c12c83cf04b60a1a12cc2591ab610844cf825b0b9a216c97582f685ff0bfc14542e58aee) (ReplayFast.packedGroup 6 0xdf404e89b106a21c840158259009e06fc5698ae105460abc08d85450d1e22ac05c8e01158102764d884ff15b22bfc56382330986108a04ac02b04b201bc04a8721062a301c64081bf178232542a787c90f9645b43b1885b266a2c640da8a9e812b01bc12c8c67189e06fc5d1809514fa4cd43b0916d059609a457c40958dce2f940da8af902ea0e34165925d0edd01a660d8721187900ae04a818b03760e4c3ce809d00d200ac0ce8a7306960d14184816c833b00ac034809d065606720d2c2bd0025062e0158069013a0624014832b2712307a0c4caab0e3e2a0204ec095013a0e6c034802b0a4606240dd879d14e630cc1a58aef0a0a13041448c4701cf0d8c373813702e6117c08b8ddf26f61d848b68809099e039c4164189813a0254034802902820a241a541418486307a04ec32b012a01a4015852309820624144823703761f64513409582820254034809d0156030c0c5416d98922bbc0b68b9883173124577838f035d027604e818b06da0504034802b033a13040c4851924ca229a0cec2491555062e0a0809500d20d14034802b02820974282892f013a1ef40dd888c828305040618095013a01a40158a7315de239c3b78763169a3dc41a78dde828300ac0a0818b065626c450c418b828202741cb802b0316084c19589b11429062e243814102960274034802b03163dc419582af070e0d3c5548a27062204ec37381f52505062e51e85050f7a2afa0a0c1bb013b025411e80690056069438f818b0a0a02740098c1327120c241c08217134d03c61a580ab15de30cc184819c813b05040c48309013a03c20a0c0c308ee1c5c35e81410d1e4a7410686fe831702545318aab14e60e041a88189062a0c2411a83cd03161f2451387af08ee1aac9c541a5812a01a40158c1f06562a020cec6411731050625e88a68267298c54a8a270efe2a2c18482350c3e2942078cadf251e02aa04ec13309fe03c4277819d013a4a3c619409d90b61dbc3b887630e763a6c5cc81410546187c25e809d0bd106761aa813304ee2bbc1878efc81e304cc2918487033a4a3c0788c33176e0ed463b40f18a46216c3b8873b097a03c40d28bb302820a8c04e861e833b13fc0ce8483160d08f6034802b046e141404a84c1047a0afc623423d8982141439082bf183d08de5408721155107c61b492b5019618e4185823d1a5a19f41d682c3075101a60f883fd005607c40349373031101a601583d3064207c40dd80690a0a1304291832b06ea1c6c5788c3511ce04ec3598461089608dc3b843758a462bcc2bc8c4a8657141426082be864300ac03481f10656062424382c9063a17f4775930d1c0219ec6ac8047052a0c82195c06903e200ac19384c109fe0b2415f832a864f0c742fe8e010cf6011c2ea832680d301a401583d280d320fc0f8843b06f20dd40f8802b0376101409b84c10a0a148c15f8389169e01a49bd44058982141415f8ab285db02e41764375805620fc1ba83d3837e06221bac1f108760dd41bcc31d0bfa01cc700867b008e083c3a8911501f50dd60f8802b037628545188175146e28b451f8a2f10b60d8411982af070e1b9c709432780e6011c47f81ff001e46f2176c40b0cf10b26520871b147d07c60f8802b0ae60622122c24511f507c60f8802b086e00a4260850505921c7c39082bf18950b260f8802b086e13042828029057e23ea0f8c1f100564ae20f8c02b064e07c4390802b08ce025404182c90a0a0bb40df8315104e1d8c3e5826915c2153c56942c9859228a20f8c02b03e20c9e094818883e3119c0f842ed805606220f8c4870a86009401581f10a0a025404182bf82760ca2041c0c3010507c61648a1c834b13fc0a085e8813b110430c408395ca1c84578402b83820bb40d287390d1e0de40158083002606d42b08951021a0f4c27f880c810706941bc80830ac2043401582ed013a030426084048183342409983790ac2043418480950e721a3c577827706a20abc2a2409d86f215840868d09012a148c2438543004a2bf49ce8c1e81070694684802b012a0bb439c868f0a3a02741a582bf010649e41ba810d064d020e68482bf012a0d2c09987390d1e121c0a5830f055e05041938e97118e04343b886ab02fa1ecc39d87130e2203d407c8303067213ac100810b0182020c1e58618813b0bb40f8809d034a34240158523090e150c27f80250a9a20848b6806f02762bd409f8be085db06943a382ec864f22847448e96834b06940e084c10056025429181b506ca04dc1938c47023631c44448c46864f140c3908be90c7e307a15fc06f160d095e0da889a83f707ec63a89a117d507ee373871b24ba2fb20d2c2ed036a00ac04a81bf034a1c8426180950a4607ec1c184f5026e45b43e482570156136c5cd4257862a0c9a0fdc721098602545708af115a604ec3f8831304ad06960e084870a860bb4012802b012a06d429181fb0c4e00ac0e082ed036a07ec04a8523090e150c01281a50fb230820fdc095037e2bfc5728ad9158e13042818233070e108a0bbc6bd1bf903c62808756813b01bc626402b81e20afc144802b265a1ce42d3837907361bbc0bb8d49113e137c34d81fb0aa249e49b7915d02fa03d404e402b86f200aa15fc1b50382114c39082bf06ca00a42608c4708d30c5408d864c88cf0b941764453836a070415f8afd0052)) (q (ReplayFast.packedGroup 6 0x300a121c009181508f60048bfa847700245f3423780123212113c0091545088e0048c308427002458f420d801231ba0fdc009164107560048cb2836f002464441af801232d20d2c009181d067600481c31881062e2998c32831300240e38c4082db28ac9898aa082832cb41ec83f0825340cc830815721e1047625f868880af31c40048c6d00ae04a208cc171068e0a7a02bc00918da015c0e18a8280af002408c8c7500ae31b408e841b18cd047600481170a160e440a08c6c8233002402b843918d9015e0048c5f18da144c28b8c551506062457f805718ce046463a88f517d6045c1c6816c80af002462f818915fe31b402b8c7511ea2fac42d876f0ec6047202bc18915fe015c08ec0090bf631b428b8a83098a1384271813d1d36377c0528c2125d636d448588db23f224e41d7811c831300240de8c6c82db002463684fd028320c42b8880c8267167c35b4119801231b408c8129837a2bfa08cc45f0a5a1ba40ba839108ae1ddc27a41138de21bcc01140c1837a070c06040f18a662ff2062c3551c0a3792061d17f0c41030630085fb018203140618abe818b17ec3008b6c818714cc5bf85791479030626582d6815702ac05640bb8a2a089a056c39b052d02ae3fe9348813b002465a8aa7115e311204ac009009a2dea041c71d155501a6004806880f3002470a406f80122d62034cf631641013e38e8b24807f002464e402b81960cda014c1750231006e18783511cb5004e07b80368013006c01f8013005601a418e804f005201e400d80690026013c18e8009003607040dd802b007e2234479825c80d300ac009803f003601a4027806f005201e6004834480df006c034802b06322d32034c01b037607040158a3d11e62afa015c01b0026013c015831d047500ae00d8013009e07049b9803f005200ac18281bf059e06ec05680690e36239c578406991ce2bca015c01b0026013c0e0803f26e60b2499a876122da06ec4738928802700fc00d802b00d201e41b680291876004c0e08519153a1c0c99a868f042501a601f801b00d24dcc0094069803600fc01581c1080600a40348c3f0e3630f2034d3350ec245b4034931923fa0e52034c1bb003500fe01f801b038216940158a9d005230ec99a876122da06ec13691fd162d00fe00d803f03820e5c2d2802b025206ec172879d04da06fc1938b4914722dd40548aba807f06dc00dc01b012a00fc0348029271101a60418095003600fc18a806901560c244d3871f00de062499a87610ec645b43e5854f182602742e08950813b141429f839901d606cc09784c30651020e00d809d007f02540378069003600ac9a98219081e096432580f100d201bc150832f012a02ac28c87030d1e211c00d8069012a01bc20780ab04320a84197803f0ba6192c015935304b21afc29e8083026502ae027806e812b006c0558095034902ae04a806f003600ac9a98259183d02562a180ab039201a403780950036004c0558a81266a1d840b98309134e02ec08980eb018a26ec5ad40bb86b231cc5f486e9071e08cc92240ab812a006c04ec1b51362254204ac2bb00de01a410c840f0a7a1afc150832f009e146401f87030ba61a3c04184ff042e26c450e408381921192037c069003600ac39b806f187609646a4845509de02ec54e861718fe0b145df406f8056006c39b8069010601bc63f8289061230146498bbf07020a8c1e687c90f9645b43b1885b266a030454e40838056006c6324069803600ac2a1882f00d24d4c04182590281020e00d8543005601a44c189b106c901a625a87211955006e00d809500d216bc0094069803600ac041804f031617f470081d512d601a438f8721003600a4122868f108e26c412b8aac80d302540158069013a006c0148244813b02540158069013a025400d802b076210dc02793350ec245b40c588e71136044c07580c5095d027604a801b005601a404e83d680d316bc0278068813b06d400d89b11135025600d8095009e02ac38f8721013a305431a8e011685027600d802b04b2025402781bf01561c7c4e3816d013a030c5798a77186e21246ef409d82da02ac1c0871f0056096404a804f037e006c04e86351c020674520850504f906761518b36813b0e043e0809d086d05b60558381003600ac12c8095009e06fc3a382b90f820a8c1e687c922da06d40b6889a8317006c0c540ab812a013c00d819d015623943a388d9055e0c449028a58833b00ac12c8095009e06fc0ce81fb035e2b945348421172106be0ce801b071600ac12c8095009e06fc0d741fb833a006c1c5802b04b2025402781bf018606be0d78d370c6a23641a78e010d1e07ec37484ff041a085e08b934504271d943d482e2841b0abc27f8a4702360c44261822283f7290418891e2835f1f0421b8819055e08cc0b993350ec20bec37486e718e9067600d838b0056096404a804f037e1d1c12287c1036a226c0ba88e703f61dba0c5c543029d05b642d8432813b141410b40958056025400d80830c6a380404e871f16ed02760158b56812b006c0094083893e125a00dc83f048e006a034c06f189d006e0158259012a02ac061808300d214a402781bf00361c841e08b9a8037013c150832f10a61afc29e8529184215e453482ed0ac2118c264801b237212ca04ac02b04b20254027840f0d7e214c15081bf0672) (q (ReplayFast.packedGroup 6 0x114c19d854f1bca0cdc1dd8436818f013402b8347035e046c06385fd029d031e29a814d0d564e7431b84bb235d030e1a58336802f112c0638393026a0e24061801704d214cc24284e0818f06ec061c4e90186090c06380eb08960dd41bf8017050606d409782270a2234941b540c7802e030c1218375072613a49a984ee81870dd40638393018613a2063c01706a20dfc18882af003607d4373844a81870dd41bf8017009a112c4c1847707a606d4355813b044e14441b540178312005c13b81bb07260704113836708960c5c1d6839703aa14d42bc4017831213c4026844b06ea139c1e9882f02760c4c00b82ad06720ad417c80c70616074435280c30726052c74690770d561bdc0d390748187112c1ab831301850746189837f03a2090c134854f07721f241838392818f0dd418984e707a601344178017055a0ce417c8341066204ec06381f285f31c5c389844d072507ce1a0804d04ee10ac35b80cb22f9031e22586a5122207cc69080c70dc6043411384bb1181005e026882f002e0e6c676836f03a21e4c17c436f809a0dd427383d3105e0dfc38b936f11320e4a17cc04d08960dd427383d3105e005c1cd8ced02760c4c0e886a505f211dc0d3814b20ea1bdc83b42f9809a112c1ba835709ce0f4c417839b19da0744352813b06260dfc35585f70dc612ec0618ded0725030e1e9813b036a158c1134017809a0dd427383d3105e1bbc09d831304860be43e4916d26260e4c0bc839d0e2e11dc67685d1002e0c2c15181b501850be612184e707a604ec22583750626153c13b830b102e0dbc0f2868f05ce043425f850905f24d5a273c3750626013427484e726a609dc150821904860ce419d854f06161e4c0f2917d22d6032c35b44e78f9245b427a84e7072513d6026898289cf139c8fe44f183120c6c13b44ef88d20f4a274c04d105d139e299826889c3070411344df84b214ac29883d7081e083226ec5150099136e11b8b330c3a2dfa1c7c60903be19ba1c2c117023629a21c0c38104760e3c1064381870a0e040d244d98dd21b9c0d744d780f20c820f7c1ef086d10061b7826b0802099a183c7af1a4a0c1a26ac537098e15ea267d06f1e4e056c89044c396da3ed455f40c381860e2c16183d709830d8c2b140c386fe030c0628436897b14bc2bc40c386ae0e9c0618226809f013c59144b786fe08ec1c68394846f08dc25b81c718a512de25b823709822c1c2618237098e22d463f44b7899e323411b84b70a6e14ec63f8b0708d212f40c444b7899e323411b857b096d133e11b84c309822c1c267935317e637943b0916d10b631da267c237037a31fc25f8313027608dc583852f10f6045c261c1c3151513060de8236897b4c9425bc71d191512d608d818888970134225430f861e15d2258c1f5003512be28a8860893f0c6c370449d809a0cda20dc49d08362b4224ecbbf093a029c24f88b5174d127e24e82c503120d9c18c849f06fa0eb224fc30b093a0b140c4932517962efc0c580a688d312fc234449d83860c2a20dc1bd06150b1605382c5251e2efa162ce9b0ec20d6c09a916d1ce62f349a98b8d055e0c448fe84d724c5029e0538a17037a0b12053c0a714a1006e09a801b0aae151a053c0a709960b12053c0a7093a291c1c182c50836145452992a50dce1c7452a889306e6290c5228135055e0c4c0fa8546814f127452382c5149a14bc09b845f097e029c52a849f264a11a4522449f8e3a294a053c2c511ea029c16b8a431492292c0148a52893b071c162416b893a05ac0b281631e15127678c907102c2405224dc5331561125e18882af0d2a462a24ac2af022a3c12193c04d01b6114c0e082470a6602a2172c2e50445068618681c7037637fc1b38333086a068406a85d906220b961d480db08610686188830d1bfe0d9c0e38435037604440e082b906da0ea4299813503420bec3b787630cce0d941728326886b0c4411144138b4616a433e434b877209b20f7c2c30e3a0afa0eec6b90d3a33b415a86db065e17f41ed41878ade0bb202ec0cb0c7210d2019c03303de166c4e0805d0e8a1d0c8e6866d03c2061c209419d8b260a8c0ee861083130d2c0c481bd15dd062e29781370ac906260c48c1f033a29cc6f2876122da062c8fe400980123442241c00909d108260048208809b0024026447f8012135223dc0090f1511e60048e5688df002490d446b80124a22233c0092411119600491d088c70024733445b80122e2a22cc00915b9114e0048c0c88970024658443b8012321a21bc009154910ce00487228843002422d440b80121162202c0090e4d100e0048c9087fb002458a43d980122a6a1ebc00918c50f4e0048ca48783002465343b5801232a21d8c00914490ea60048aec872b002457d439380122c721c5c00918d90de60048c5086eb0024635436d80122e5a1b2c009184d0d660048c38869f002460e434b801231021a3c00918850d160048c44866f00245e3432b80122b3a190c00917490c2e0048bc4860b00245b842fb80122d2a167c00916610b2e0048abc859300245bd42c58012293a161c00914fd0afe0048aa6857b002454442b9801229c214bc00916f90a260048a3a84fb00245b0427780122de2136c009193509a60048c9884bb002454942598012316a12bc00916d509260048bf0848f002453042458012) (ReplayFast.packedGroup 6 0x3ac0de8015050603e400c801704e21c741da82970bfa3804107813b04560804016409b81d606f40dd81b5002a0a0c00c804d014a015c1eb820d05860d3c07f8342803303e41cc80eb002a06cc2758283036a06ec0de801701b2005c04d801900f1026e14f867b06820ccc2fe85ed0be6046434e8cf50d9a0f6a00cc0a5009a19740f791f90c2e16246c8868f013633d40b880b9082600646ac83f4813716246a992c3085e0fd4966809b0d9e0fea04dc22d033201ba023c0470cf900560da81bb037a005c026839904e217ec492809b23fe03e405088d1047205e4231801501a60c7c788902d019e41020bccecb11aa0c6c91a91f8814317ec96683f5103a47e204dc925036a47fc0dd81bd009a03ac1cc82711376118c71e80150472034c18f81f7206a40948208cbf1ebd00b603c871d005a0d1200ac39901d609cc00a83331c79005607583991c7a0d240bc8399069a08fc0d681b5002e036407589250136028413d91f9002a0bba04dc1af01f61a7c04d82ee835f17ec2f791f9085e1f744568b2c83331c7414b4197855e0e0c18a8351096104861b88120832b469c093417d8c7219f20bdc13b0626158a0a4c4f30ec104e62719220822714dc32840cfa3d6033a005c00b0ef904265a8831516bd03b67a68f41091a3d42005c00b0099034e08d81170571033609c8b2c8017132c2fd91f90c5e18d4005869b04be2522005c4cb001603dc2fd82d70a2a1c0c36c86e3065e0ccc2e892dd0532249a005d1f90c5e17ec26584d5262a4c941fc83fb259a097c37d869b211e4e64005831e80fb3f6c02640779f8a41b4839886f20dd007e08487d707f606bc03b81130b5a007c25183f880ef1f5c08483f9019a007c25384ab07f601f40d787db237a05ec03b80ed05e246ec0a381c3038e008410a831b029203ec21680d3103a13e470080a1236a23142b692388293135488a829101ea0a34322834d06f609ac0fc85a90c8648e430588c481db06f403bc7d702120fe4066801f094e12ac1fd807d035e46f40bd8077078e10b40fc817d02860524076824a82fb033403e87db237a46ec8dc81950a3605f40cc83ab1376445433c882e832b06c44dd40cd82f20bc434240a1880e183c1204077803e1f5c08483f909560fec0d7807d237a05ec03b81b52376051c02681c1014203ec0ca88c5084e10a40e840a1a22a0a44146834d032e2314066860b03a101de3eb810907f206bc03e91bd014203ec075807703630a340d840a1809a007c3eb810907f2129c25581af00fa46f402181d50292028420e41d580fa46ec0a3802101a608e40d841d18cee20ba0d8c1c907564b3c1a641af8212007c3eb8e5e8213007c10d820b2622042449e85370bde005a084c07d0212051c00f821b262215ac10587830fae238c3b6814901460f220bdc01f081e14f403e814702124d4c12d401fa59a1f5c1fc87d700fa086c2128d710416052c108817b0212007c0de83f1009a005c0fe86770692077c0d681f883573a6c8c285e28353143c3ff87631bbe045c25f845f064a10443df418380f6356208ac47f06f1031e1ab83610641030e4ed817111b501e6026803280b7046c2a2403380f20e2c019821300b60f040da813b086e0c4c1aa8562812b33b4176405b8066084c0da8033042614fc03c838b002e10dc20780c3035605140d4814300b6025410082c904e204bc00b80c7005a0d1a063c84f0bfa36d418d81190d4a0752016c35506260dfc08a82af06061ec43d987630f4e1f340c188a1092a00b41d3409587160c4c1bf8299046208fc00e814f0bfa24cc47b831b03ae3f5c1a3405b8716031c164845309b217f404a81af00b612a424f86d90a160d1c3478216835f17f40b991e70946127c34783470362085c19b850f03d210ea02dc5fd00b6249a063d1bd0baa1df2061c26d035e14c426c838b02e614fc189837f03a2114c063864f0ed2053c6f280c50ec21dac151886d066e1c340f486ab0876030c25c41d181d616f2063c26d035e13641c5853f06260dfc229814f012a193c29881731bca03143b0876b054621b419b870d03d21aac21d84b30187117422b40958bfa0d54189837f0976379406286890eca0a8c04287a9066e08ac14081d7092a0d1a03cc033009a06ec1094033802e01e40268095068e0c441578135071200cc0d78d630ee21ecc18182010592013418e85fd045207040eb8907086d00ce026834706220abc09a838902ea070421b826d022a0d6c299939d1c1e47f40a6876f0ee61dc435587630f4e1cf43d982f3040e209c171849506060c9c32584d109a600cc2284095809a0b241b3804d062e08941d681c1035e0cec21b8d630ede1d8c02685fd043e0cdc49b80f922f901e60cd8017009a015c18980c700f2025441f8453034e030a03cc04d00ae0c4c1bf81af1ac645b43e481d1074e0d541a981ef00f20aa416441d1809a015c0d78d630ee21cec0e883370546114c0a781f303b20f020f9c31b0bfa36d40f984c90dc507ce35289be83ab1b6c25286e283a301340cd814f034f0aa40e440c7809a015c1a38017018e1c2408d843310ee19b4026834706a20abc09a831306fe069c3ac876f0f621f2c0b3819f11f20c0c2e288291d69069e026834706a20abc09a83130ec61e9c16381d708d20f0444981a708a609b43e4916d027d069e02688930542)))) (q (q (ReplayFast.packedGroup 6 0x4264079909b07ca3c7c00280b70286425a079c04501de0f2c1fa8013008a03bc1e583f50126011407783cb07ea121c84c8005214203cc7e68067243a1562079c48701de42842dc80f31ed2427490e87d500da482c844920d087e1104852404581de42841ee83eb21363c7c0a4909702b2057c82c902300a6051c264804482930fac78f83dd2136018407790a10b721b54853858f002e178433e883b103a49649798f68828f00144378fcc81df03bc1f78f1e81df03bc0024143882e3da40af8159204649f482c412b81ea3da2077c4cb01dd03fe3f187f9081503be00b83e321360fa484c80ff0256428c2df80ee825703fc8518671214a1104205921910ad034636d80d119e1015602a8c648223044434840e58dc61b84072867a82230da43ce833b256a071c03c81c106320ce41be8111025607348fc877d0286185c25d864b028e0bac36d810d0d56074c23c81491b721d848b6886d02461c34739852d07f905261d88ded07b1051e3258ce90d1e051415f810509920f620a2c3630dfa21a439f862082871b4436585ed05d639dc0dc92f719e904ce1b18361014d048e1da81fb25020692014c45f00520962072c68301c9046638e8aa8805314cc014402b805607c2081c31b02d103fe01a847a81e319c409940eb895e0132074d325009903661c381f4819f0e6c249400f801e071205ec509084502b60da81c307f9015633f8caa80672c5c0048a9d00663192004c0090abe002435f84c701821b64025840f00aa169408982f1063e4c5c00dc093233100269a98079001202b41ab8017081e01541d48509023625f424b4009815a0d5c02a8009086208f418a8533055e47f434a91d28013002405686e700aa005c10c82a1037e192c197833b017a14cc06d885b0ee61cf400d82fb06ca17f41ff845113b60f2c6ec8960817b065c11140ad8b4a08ec2d28055069e0d74207839504b21a5402dc2af062204d408d90cb027d0026207804d00aa1694004838b072a08ec190834f0dce031c0ba8233055e3f6434a811b0622403a004c40f00aa02b4004849d06da0cac00dc6e7032d00260568055009a493c00d82330546103c004805500b60ea417282fc80b70abc151869500b5006e151840f009a0154109801b068d02b602a804d249e103c004845908a6116c21886e708ca08f42998695055e05d48fe811b0ede040c2a24055879e0152050c081074e1f248b682cb0142345c11e40a190b6095a040c209059d015602a801680b3016426740558d7e131c02a80c1116d0156263853d0c0e1afc2d284c726a60dcc150833b081e060499280ad0102030436c86e10d4a028435b916b155e01540e182351501020635f84c7010102b6150833b065e0ce4263837303024c9405682ef05ce1a9418d86b722d602f44a084db2072444423990fe817b136c81c911102c23c92056c4c70d7e028406086e081430b7c06086d880ab1afc1b9819b01821b6416f82e126a64c9429e80a10aa6044c28982f1262e0fec07c840100a9028618685a5015a131c050804d06c60e2a056c19b02fe16940e4819b0d7e169406086d9264a015c186855f022604bc178931707f60214055c1171b11028625d88dc806700cc05080331bca04d41c4819b0ec245b4261819e806702f400b8313026a0e240cd9353269202b4055814b0d5617dc0678189006613340a640cf863607b4352816904521b8c1f2829500ed02f600b8313026a0e246f281170a161d943ad81670c0202140198189264a0c6c49b805481430d5400b813526a602b43558b6d16e614cc110405580aa3044078857880ab05fc00b80550546106c59982c5098e1afc0c480818182127a02ac31307120312013c61309f50086161838b06f209641eb86e719d205241a140018ed216c402a80cf00020f241f082b68003033c1f080fb004200042d8805512621a1494f8215004e0a4c14783dd07c2020405082d503fe098449d80bd0245008600085b100aa24c434280270ef6008406c842d094e1fa206cc0cf07c203ea010c5b100aa24c434280cf004e0a4c14783e10102000400a80fb2376051c1a6802104c2064a013c3dd0cee009c00b40cf92621da414a80cf0cee005c2d8805507ba009e91c8026819f176c96f93010ed20a34148800100aa1a142d885db019e03a406c81ff04c6243206cc2b305aa4d0a067c4a7095607e2050c0a1019d009e2a985db0102009a050c0a102d5033e0b5891f02ae056c788405980b205944ab408d82a602340ab81611e3502e626e83770e050236827901902b63c4a008c4dd009a0ddc90f931d061246940de808d262e20744b180111bb10236026837709ba02e41288139037a4c7436993250386049c26a83fb01f247b40678267011a02240a58668819f013499280b9038e0c7a05cc04d061202ec2f880b880230044007931f01f502e605c85d7083d02e6265894e814305540ae81591e29026e20a823680b33cd40ae8f1a80874cb40ca402d829611e4835401985d202a200ac01501d60e647058143028a06f400b84c90bf6006407c805900860fe472f88a902de479c11f8299003e1b7c196802d26a900ce194821723620daa00cc9bb01f6023c0b7401581d6005414181bb037a013400c89bb029d00b6352869d023100660758015050606d40dd81bd009a00b400c8032805b01340f740198136) (q (ReplayFast.packedGroup 6 0x7b4040801681ab06ec067c021008d02f62fd80168043008400b409d802e008403c81b5005614440dd809d069e1a5410b409d80f206d4026871d01390076102801c815b16a44b140a988be12fc0c640a18a6a02a2048c51307da0fbc2a980f909da46aa040c93901c901fe1c4846b072901be34a85e310ce1ea48cf405b826a0e52023c0170016053a022c4bf0a16045c22f852d02e60e441db9379106220343b786ad0ec61ffc09e847d0352166401d920f0e6a1a62014c391031500961a2871d069d000e8fc8003004a00a40ee80470f5a0112023c5fd19ae19ec49c88ff13bd011623180470089000e01280210632000c0e44047819e18340a84003804a0c6c18c830d0c2e000c1b88047008a0e6c7208150808b008425b802900f2031c0224047804a00a403c8319018e0c34010831b0682033c25b8045814201ba012c0450382012401480790012008441f84b7004a011c02d8430804b00941ca834f05d21f6202dc04707520db41dc8222808f1b9c023819706560ff411984bf0179011e122846908b101160048021008e02040698127063a0112023c0210392011c18680090742049c069807900421c2423c814b2026101443e87a324e211e4069802b00b60ea4237843105d20e34432405b84ae016c00c83fc80b714ac05482ca808f049c06980090042011623c814b03424052014c07f00520c34024846303ca0352014c05b0042002403c86e70d0e011c03f8045096e11e40148090808b03cc11d4029808a0f5c0148378812311e41fe82cb034e0ea42238d730fe101162c3802b06ae1b9c17481a310ca45b408d87c9074e0114154830504ae163413e40458dce01141ac858d06c9016e010868700fe011c00480790dce00941ab808101e602440d3846f097e1a54056805b080503ce12284590492163411e40818042072203fc021001211e403c839703821e740d081e70056034c04888c0804301340dd81b5081e00ac0b980f313ba01fc08a802080ff27740dd8015036a00ac0268079039e17dc38b865b06fe37943b187cb115e01fc12a84630102031203fc37f009201fc21882a306d903d635483d681b70cd41e4402f862600ba06cc4cb0dc50356049932a812b14dc94f893d054d01761aa8353014d00ae0158094808f0f1402e402b809a011c053802b002e27740f740738bfa0aec0f2831b050201cc11787510b66449c0ce90b0808f01e4023809580560722023c02b0586005412382a3002e1bd40f787170012073c32d85f3008e0ae412a8288808f0f6423b86ab00561614161402b812a091c01581cd057100ae12e8095048e00541d88533055e0aec04a8247002a0ec41c4802b002e0c4409a91fd0ee21ecc181820105120c742fe8046812b025415c82af0056029c1c3804d086e1b9c0dd84670762459c3b780fe812b1e740dd83b108ce00ac0538233070e013421b81330dce0e5c15f8d630ede1dcc395879704ba036c32782ff1c1900ae0158111002d00ae0dd80950762119c02684370dce0ae4157835d062200ac123838701aa0afc06c8d6305121dbc3b8831d0e561ecc181820104fe005c7f185fd0ce900ae01582bf01ab079c144402b802a0ec41c4809505720c4415783690a6a358c0a687730ee21cf43d9830304020a1400b870b01aa00ac775825d01ea0af407b918110aa0ffc10e8e930ea6114207fc85b04b9025609a83b080bb0174475817703d2025474940f3873a005c0e78177030d037e04983fa81af0cbc958407f879a0e9c1ab834680e31c7401f405f8bd6101440d883880930c4c188834e808b1b9c1118435055e0d7406c40358b7e110405b403184ea0a2c247848b20fd00be1888b44804f012478f8045213e009c0ad9058804f012478f8045213e059484b802f2132009c85990a0805f009c85083df2136012478f8061000a011484f816102ca408c84b8101003e42242e3802f0fce1d2c06f8086805f012478f806124620f5422184870f723f32013c5eb1076009c0248f1f006200bc0389022804f496401380352112012478f8045213e05848118107036a4cda01ac049271e3c7a013c0270812012478f9099025600d42c890be804f012478f8045213e177c079909907ee04ac2388473214e408c013908900be4c2a013c0491e3e011484f80ff00fe0b6c6fb933705c247643b480d70a7e0e643c78127094e063c0c880268257177c024804507ee16dc8f390a881ff059484b40f381e6426c03f80491e3e011484f81610256408a079c049008a177c1e583f881bf00bc038d27d1ed1012607f83e121360fb485085b900920014022909f00e2408c07987e30ff211d4853931708121082038c0710286049c04981c1063d01c60a180ff07c2426c1f690a10b72011484f82e1214e163c038905924ce037a038c07101fd050e07f8045213e425c0ae816320b2408c038c07102570404943922a81e703cc002920d088603dc7e640ffa13203dc07c8fcd1ed200142ae902121360f9c85040f3890e004a077c139054d02de07f9230808b132c05b8045213203bc850800501e620d48d1909d025503ce05b80f3213603bc8508045213216440a190a90942060c96a90a4828703bc85080452132164448a40b7808a4264079909b07ca3c7c01a80ef214216447e6916324b220ec05b80ef21421b3c2f385b7215102de07790a1008a) (ReplayFast.packedGroup 6 0x2c01691f90032015c3be86170c963644037409580fe1a3c0098095001600b48fc801900ae185c6c88a84812b01fc3478013001647e400c8617119202543b7816d1b222c9c9898cae812b1d8c4318095027a2ab204ac5090df9004e00c80a500260074023c00b005a04043be864b00a2011c02b807b195e2ab4464817a80f701ec040ca9f08c228a203dc35500f60bdc6b1407b820a2c62023c10100a21df4325802d0016011c38e805c80df29f42308a1c80bb01740828af880bb14d4230812a808f0404028803f067a0c342fd817d005a01740238c6916022a1409b84c080bb14442868a8e808f0d5c080805123f2185c0238aa101b228ac0b6852f0ede1dc4431873b0dfa1a3c03f86ab1ad1011e1ab837f0202014401f833d061a011c3548b1a80a300fc19e85fb02fa24e43be91f9005a031c0e9807f0042030c2e982f112d20f2406f831e808f062c02385788027029401f80c70bf6002c03d80850026007401691f901ee024c047804f0efa24e404a933b020648fc1c7802501ae13942d382c1061a0c7c02892a7021a0174037808102262bd2040c13523e63624547406f961247cc647405d80de015c02e8081145247cc55640819bbe02bc3b08ad309362ee2037c06f015e362409a812080df01bc5428a2b15320dfc09a85331c1d01be8f98122809f002c8fc877d03be4b0c91f86c30b4e01fa009c03f019201ec05280cf09da01bc1f0804f0296094c04285fb001600b407b809301021d241868013009e148407a824d014e4bac08e80f3025503d6027852101ea0a1c09d906720d621bc7e140f5825603d41bf83a701f61f2464b849b163504ae02b8af90af229f207dc0f506fe0e9c3e4871d22da47f458c407b814a17ec01f83f901f61df4095807b01923562095c03f0bf60fe41fd800b23f21df420992c304bd048e38e8a1c82432b5438e8ac6817700fc05d411fa2a6451c2469082823704ec09a8b16817302e495d807c822b044402a41138e3a2c2a088c1370029040e034805f00990406319895481c7038c82140ffa5ca456207ac35706aa2a7a079c6c7178103be0248d2d0099039606e8f3c81b304ec09a8a2281ab454c8849003218643b2048c42123f61e1a000c22d000208ba001c0910005025604a800281a7036400140d181de000a067c8bd000503264a38002818f04e400140c38226000a060c4d5000502f60608002817715ec00140a38176000a050c439000502762af800281134754001407f8ca6000a03cc2d7000501d6937800280e7181c0014071a472000a037d1ab000501a629b800280bf1314001405b8a72000a027c53b000501362a980028097145c00140498a26000a023c5350a66325a01fc4cb000500b60e38002805711042df8fca80430cfc001401d837a000a00cc1c30005005e03a8d58802b013c57e4003802e000c00e8021002a00b400481c1072e01e4015879d0596006417d402d8efa00843258047005a0c3418c801505960a5c2418491060900b602381c1005600fc08883670f3a0ce42fd80210cfa034430b802c808f47e43048671007e0c64012403f838200ac03c8021002a0b2c14b80a105f5009626490570599008601283a100410096012802180060082012c025063601e470086170bfa07041128367039a1e7401588ff0cf624e419c864b005a1b6c17583af021a36e43b188710ede005423c81231ce6391c1fe402d80f214443478144804b009400181c1005601e4700861701a636e43b0916d035600541a28d630751009603c86e70bfa00541ca834f004201240ba805b06ba1c240048cd7055e08ec12c813f0766017c0164021802e007602385fd0cf6192c7008617002a00741ca8071041a14c401080790392358c3b7877510c621d438686ab007e127c012834e807f380430b85fd002a0e5425d85090fb20d3c18d82a90db6031c77f402590c6178c03c401d802e47e400a81c90c2e005c03c83570096008400a804d00e60e9438e8069007e135c47081350ede0a8c14b81a50bfa24e400e864900de00946a08103021a0214707406f80f20abc037401d8bfa218c03c861700fe028c28d80c911e2048418d811f01120072039c617002e18e40398079009a136400a871d00d206940cb829705520092039c01700f201c401f876f10c61c7406181b700e601fe2f1834480e70054026806900f21c7426c8db50b1a0ed2025c04b00e301c412c404b80e608342988015072a005c02385fd0cf6192c03f80211ac611843ba83d710ea1c34355804a80e70c4c039407f861a011c03c831b004a01cc00b820d002a0e54700861700f2358c3b788630bc5016e00a805a80e301c403c407380f20d5c01083a70f9245b401fc079002a013438e80691a2e00fa010c01500fd007611681eb003900560dd80cf00f206ec010807301ca1c7400b85fd0cf6005c2fe809d063606ec00a864b017a113c19040bd8376005411d802100e6039403c81b500560d8c0b983810dce08cc05e84df0e1a188417a83c2817b01e40da802b111e21c2039c0170bfa027418d8079036a00ac1b18021002a06ec1c080bd0976013433d867d1272192c47f80d50e3a069406280730546135a06ac31b01ea1a246da8085054a08b205ec1bb004202f4023831b013902f600b8015017a03543b485ff07f10396189820c81ab027406a80bd0452))) (q (ReplayFast.packedGroup 6 0x416c04c4007801a000c1f880f7011e022c04980c70002001c0109145224244242dc846d24ea001487685b104ca3a4c3a491ed05a2007c08582d9017e036a010c007001a000c1f880f7011e022c04980c700020084881911f24ea43a400f92dd229616dc23680130009008600183f1011e019c2dc8021090e040c1ea80710fca162c704402180ce003400183f101ee031c012802b005e0084246828724ea417a010c5b9011e022c0498020805f00740a5402b800243dc93a90dc804b000c0498025003e1f7c370402580ce003400180f70116024c000802500ee12345b4844904224492012c5b9001a000c1f880f7011e022c04980c725ba00c4010c3d50fca20ec0098611006d004e1328e930e920b44980810b017d001e00680f900023e9c7c98f9f1f0e019c93a8f7925ba001c7d6400d800603dc07c800d00263e847d7886f1ea1004e049808f01f203dc001800d07e2007401680131ea6008408184dd00e2104c004874e80433d342dc80011e9200847a2806d0bd620cc90583d5029603b2010d2dd003e3d5c7a0806b000d004e04980f901ee000c006801307e200040108fa31f0a3e4493a8f7725ba007c7b281571ec202d436c40218126023c07c80f7000600340098019003a00b400080670886002c4378f95004a02dc06885c7074647fc00f8f5a8027102406484210fea482c0178fa11f5e0aac7a8400d80060fc407b80f900320074049802d010a003420480c900e6016c69684210fea19b4009802b005e002c0108443040621fc8e190c30baa43aa017c00b097e2dca015c00d0192007400580930002021455f8b73097e00ba010cca11926317454a8b0f0e3a0112009c00d081203dc001807300b610843fd883b0bd610843fa92c5220a3fa4033802b012e110c070805d0016495a006c00d00060fc4005804b01f200640498013260202b41354013947a02bc20d400d80060fc407c8019011e024c00080850206034426e8071260202b4097804b082609ac51e80af01562f2a001c003012a003400984170095004e04a800301ee03e400c801d011e024c01680010026002c01280d1004247fc1d18f5e802700d47a6844100263d5201ac443088a004c7d2402580162da462e8a95161e08dc989850f0b41003604a800307da03dc07c8025007a00347cc8f4b00ce00d40098f9c807b000488b8fed00ce00d4009911c804b44b47fb8067006a004c89e400d8126008404a800307da03dc00c808f01424bfc8ff8037024a03f401282e1001a03ac7f98fc7009601ac20c80351ff603c47fe40258032049a006c02505760b84006402580ce018c83d400d812e00e40e5800d007a1f9c05190f9004a0f42051c7f50ef200e4126840b03c6110c2cd91308143008400c801d0296027c0509017208e12342218b688143055c83d844300160e8a04fcfbb02ae3f1a04ac3ed003a000404a913522564464010809f2092055c0a5907c813f0fb407b8ff5226a000c00c808f012647fc83e848d16d211240099138812b03dc00e808f013e025480180a11f7a055c0a58fc88143000407b80951fde400c00c8471024e0b848034095811e027c00c801d000202548a2911f029641fc0ab904d08e2049c1709148813f006400080d1004247fc0509120812b024c0018019011e000404a9121013e47fc050c4732079027e837848d16d211240099124812b0074049802d02960c7c00580e9017a1b340188054810343b403fc4732061008606386cd004101ee96e80c3259901a62e991b30012027a027c0c907f6005c1f8402f9b4220b200dcf391e360c047914001801601a4186802d003600fc017874f012646643008000805f00fc186809d017a00bc069401b861a013c008803f01d20e7c37d801a809f137437a8069005a00fc04480e9003a00640278b5f16ae2ad40228a3280d303040058009061a00fc034801b00160024016874e80d300b401f806900e64c041cf874e800300041fc406f80b601ca02ed10d2226441c4378fea80a3408487a404b801608da017c6e10d7a0332012d0f9091a4192009c6010bf600b401292bb0026137407480c10172010c8a886d3005e006402580e2809f0c541918a3102120114559404b896a106c812824f2069011e016801d002a0e0c14d929b1ce6068c2998ca0804b17240518013805a17ec05e86010e9d002e00580a1081a00242fd803f23f2334441e8b2c8017011c081804b09fa139406480130bf6002c01f802d23f200743be89390c2e192c012830d00a215ac2d485a70b56276c1fd814100fe0e3c04280f70126023c96e80f90d56035c18f82c10b0622e4086804f00ae1b9c099805d23e62bd450e8af7258e05cc6c886890a621dac096405d96022a141c4805d0779013e1bf804f1586479402ec05d0a662a6409a8d8880bb2c9c2998ca2809f1c74027870d0afe14c458840518efa00748fc80c90016014491f404f90e221d43b1877525ce358c5144047802600fc2fd800b00de1aac00e80190efa192c02385210ab60efc027837f00ba01ec0408aa1106228aa040c3430ec245b405491fd163501ee5938831195d017638e870d010221c43b1813c809f1df43258019003a00b4005805700ba2c0454284bd18d1011e00c801d23f217ec01f8073009e04c4023406f803a01fc3478013012a01bc00580190efa192c38e807a80df) (q (ReplayFast.packedGroup 6 0x5a001c00b0006006400e8a27009200fc0448aab000e032454e400788d2062407481188007001400e8007002218d404e80c101d2106c0c480030df232b4374830e8007001c0748005007e18d400c84b5024e000c25f904e8007001c0028635003200fc06080e9024e12d4008863b0006003c0ff80a9007e102404884bf2055001e04e8049020600041aa802d003a002c0068054800b00fc003800b003200745138007000a14240058019155201d41df8007000a1424064801b001601f4074868f00464c4c25f801e8047006454e401f8ede1ffc25a8480803700b400c801d143a015c53e8079097e2a141db876f0ffe01f4074868f070a1202002c0c9000e002c00c8a9d003e006c011853302ea0074989845f097e04dc3b787710e7612641e58005087a1efc0a58de28047001c010c00b00320074513401f800e002c00c8a94803700640168007002f002c540400781de002c003811700de142c05281850ec245b4016801d15fa31cc1db80c918c9004e634800d822a158a003c075001601240268d2d01960efc081804d00b6001c1c185210006000401680a91bca045c06280550ec21d9422a86ff008645b440086fb0d1e068c240815b1e1a3c5c1278bbe800f00740548b16800b003400280030025001601f800500060fe2002c003007e003400383f30b46005c0468f1b00a64bfc03580050396006416980c700363c8c36985cf0d9a3cdc79c868d0b36170c40f868100461f94301856880370804366801a802f00fc00b401380023c9a006c085007e0fe4009800d000e005c840808d25fe4c9c4e086cd2109005e00e814b05e203242be4013801a021400983f3002e0004837401780be00ba009c001001a41bc01f912102c240f400c8106801b0214097800d007e0162006c12f010a0034993803f07f24bfc046400d800e018404387432416207c042815b007e455c36683f8800f00fc00c80031e5e45141f9815b02c241fc083904c800700fc0008093011e03e407b800307ce0f84003800d1f2a448c88d8ff1082e00ec0488421215e1fdc8d1874d241e4bf404c400d800e000c1f083e701ee03e400e80930f06004c7f4800d002e19ec14e84c2802f0f841f38020802703e407b80030f06001c1f083e700263ea47cd8f7b1ea609e400f804f002e19f404d8fb0803f3d4c7d4867b1f660a7442e4017811600940014013811603dc0018783000e0f841f38017003e3fe4872809700ca09e401380130832111489f80252281009e003800307ce0f8407b8ff9056211148a08021809e012a00fc01701ee000c3c1800707ce006420b803b012210843fb87f5234619b490785550b32009c015801f0f12008200fc01f024e0b84869402b8252007c84940278076468c90785550e9a001c00183e701ee006404791ff0042025c3c480b3022e40ca010d00b08e63efa00bc08f01ee000c3c1800707ce0f8400c913722a6401400b908323fe11cc8284017a1de09e404b9137007600640ab9051003e03940024013882e102c7fc90e50fea025c0328279258a0382006d10b1f16105c87e4007811603e407b800300261e0c00683e1000e0f9c00b802720420084027804b0832009487f40218cf60082013cf831f1211cc7ae4017812603e407b800300261e0c006800707c20f9c00e80170cf60a74010902109863d1a010c29d21ae3f9442f9100802f023c07c800300261e0c006801907c2007c013859323fe001c1f3804f002e030c09386c900960aec01584170042435c8e685bb1fb900ae7c18f8908e23e32010c03903c10036009800307c203dc07c8019012600b400680210b2200ac7a88f450b7611cc2f28f3f106a007c8e68f43008249fc442402b81f203dc00183e1001a008424480f9000e000c04585eb106e1fe4210840b082a11147be8f7f004b002c03440219eea49d47a5400d8026001c00183e707c203dc00c801d204200847fb8fe10b7611b47e891ed003e027c00686d8804317ac00183e1000e408493a90e30026006441a91cd2606422c8f6801f21ce11d48174013800e000c1f080f701f200040098025004240847f6927521b500960288f8080433e3c7a484891ee5004e1378002800f000c04580f7012600040038fef0056176c3ed40078006004c03d801301f2006400390ed21b23de482f81572062007c4e58004803f0b7409340078026000c1f383e101ee03e404985bb000e007c01090fb22121b24238910e804316ec93a8f4f1fea400c2368471000a4c3c803401f81ee007c93a8fc90602402200fc01921f64424238812705c2443a003c00720d244240ab90368027000c1f083e701ee006404791ff003e004c2dd800721f64424239903680270204870400d895a052a003c007001a44d443c80d4801b49d403f90e0800f3fd480184731f79000e07b80f9003a023c0458093018e000400183f1001a001c7a78fe71ffe40147f785b908da004a003c00d00060fc407b801d011e022c04980c70002001c8918021002700142d880710206052c00940218006003407c80071f52025c0009123228e442c00c808f0072093401091ff003e414487785c704f21e240588785239a043c0ed40218006003407c80071f5200e404b80012246451c88583f1011e420c08f80210db24b7487780ff04f20372010c24d0072019c2d686c922b6170c1ea87e10e9a) (ReplayFast.packedGroup 4 0x16000400c802d15020024555800301820462001c019000200b454080030312001c0024009800606240008019005a2a040028009000f11a454e4003800e000c0008019005a2a040748aa90dce08dc0028a9d0b1a2a52003c001003200b454080e9155200240414001800a000c0168001000e003411b8c7307220edc3b787630cce2e9c008818b00ad003602d8003046e143c016800118ba0014003852f097e039c05d8056800f0004002802d18ba3194299810309ba15e402b40018002002408184dd000608dc0068004800300040038355000a003c65681370ac5003e0008355005a006400e811b0ac600ca003c709000608dc00280070182003608b8135008d001e0028de50ec245b4739801d02350016001802d003a00840b9850b000a37943b0800b046e001c59280150dd2030458b84f3161d001e0058021000a0d5400e800902f62c5a002c02d003a002c57e400380060324016801d001a2be4003800500ae0d8c02480010ac600fc0058089022100360648007000600b4002805700160034384802900a9003600580c9000e000c016800500ae0d8c00e8001013a004a002c0c9000a18d4001802d18ca001431a8003005a007457e803f026e01e400886f5000e000c0168045097e2eac1af80012749001e001802d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39140 : (runProg 6 (evenMask 217) (s39140,get4 s39140 0) p39140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [12] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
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
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h27 h42 h56 h64 h72 h80 h88 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1360 27)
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
  have good : Claims4 f s39140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,Z7138,(R u1 Z3 1)⟩,⟨Z936,Z4707,Z936,Z936⟩,⟨(R u45 Z1880 45),(R Z5565 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 (R u100 Z2674 100) 124),Z6368,(R u124 (R u100 Z2674 100) 124),(R u124 (R u100 Z2674 100) 124)⟩⟩,⟨⟨(R u65 Z130 65),Z4123,(R Z7370 u104 104),(R u65 Z130 65)⟩,⟨Z1161,(R Z5144 u56 56),Z1161,Z1161⟩,⟨(R u42 Z2160 42),Z5805,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u49 Z2895 49),Z6518,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4251,(R Z7648 u88 88),(R u65 Z434 65)⟩,⟨(R u27 Z1380 27),Z5267,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u45 Z2331 45),Z6014,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3206 u128 128),Z6690,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z688,Z4447,Z688,Z688⟩,⟨(R u29 Z1555 29),(R (R Z5414 u20 20) u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z6164,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R Z6971 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,Z7202,(R u65 Z28 65)⟩,⟨Z1029,(R Z5065 u103 103),Z1029,Z1029⟩,⟨Z1948,Z5606,Z1948,Z1948⟩,⟨(R Z2757 u56 56),Z6414,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4158 u103 103),(R Z7506 u88 88),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),Z5182,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2223,(R (R Z5834 u56 56) u103 103),Z2223,Z2223⟩,⟨(R u124 Z2983 124),Z6560,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z502,(R Z4294 u20 20),(R Z7705 u104 104),Z502⟩,⟨(R u29 Z1469 29),Z5306,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R Z6054 u88 88),Z2382,Z2382⟩,⟨(R u64 Z3280 64),(R Z6798 u104 104),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4534,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,(R Z5456 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6194,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3550,Z7002,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3808,Z7242,(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R Z5087 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1983,(R Z5643 u56 56),Z1983,Z1983⟩,⟨Z2780,(R Z6450 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z284 72),Z4188,Z7535,(R u72 Z284 72)⟩,⟨Z1322,(R Z5206 u20 20),Z1322,Z1322⟩,⟨(R u12 Z2249 12),(R Z5922 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3033 124),(R Z6604 u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4338 u103 103),Z7755,(R u27 Z531 27)⟩,⟨(R u93 Z1493 93),(R (R Z5336 u20 20) u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z6086,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3339,Z6885,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4604,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u42 Z1729 42),Z5497,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2588 49),Z6220,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3595,Z7054,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,Z7326,(R u1 Z92 1)⟩,⟨Z1138,Z5110,Z1138,Z1138⟩,⟨(R u45 (R u42 Z2090 42) 45),(R Z5731 u103 103),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2828,(R Z6480 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z323 u8 8),Z4220,(R Z7589 u104 104),(R Z323 u8 8)⟩,⟨Z1349,Z5233,Z1349,Z1349⟩,⟨(R u109 Z2313 109),(R Z5982 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6648,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4390 u103 103),Z7835,(R u12 Z580 12)⟩,⟨(R u29 Z1509 29),(R Z5385 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2498 49),(R Z6124 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3451,Z6908,Z3451,Z3451⟩⟩,⟨⟨(R Z907 u20 20),Z4675,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u100 Z1848 100),Z5533,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z6264 u104 104),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,⟨Z3644,Z7097,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R Z7150 u104 104),(R u1 Z8 1)⟩,⟨Z972,(R Z4718 u56 56),Z972,Z972⟩,⟨Z1924,Z5576,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6372 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z173 72),Z4132,(R Z7489 u88 88),(R u72 Z173 72)⟩,⟨Z1172,Z5160,Z1172,Z1172⟩,⟨Z2191,Z5810,Z2191,Z2191⟩,⟨(R u113 Z2933 113),Z6534,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4258 u20 20),(R (R Z7660 u88 88) u104 104),(R u65 Z447 65)⟩,⟨(R u27 Z1384 27),Z5283,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6022,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3211,Z6704,Z3211,Z3211⟩⟩,⟨⟨(R Z695 u16 16),(R Z4456 u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 (R u27 Z1565 27) 29),(R Z5423 u103 103),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u113 Z2521 113),Z6178,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,(R Z6975 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7207 u104 104),(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),Z5071,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1960,(R Z5621 u56 56),Z1960,Z1960⟩,⟨Z2768,Z6422,Z2768,Z2768⟩⟩,⟨⟨Z256,Z4167,(R Z7510 u88 88),Z256⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5188 u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2231,Z5856,Z2231,Z2231⟩,⟨(R Z2997 u106 106),Z6574,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4300 u20 20) u56 56),Z7725,(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1476 29),(R Z5313 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z6062,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),Z6832,(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4540 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1638 80),Z5462,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2554 113),Z6200,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3566,(R Z7010 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R Z7249 u104 104),(R u65 Z65 65)⟩,⟨Z1098,Z5093,Z1098,Z1098⟩,⟨Z1996,(R Z5649 u56 56),Z1996,Z1996⟩,⟨Z2785,(R Z6456 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z288 72),Z4195,(R Z7542 u104 104),(R u72 Z288 72)⟩,⟨Z1329,Z5213,Z1329,Z1329⟩,⟨(R u124 (R u100 Z2276 100) 124),Z5954,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 Z3082 124),(R Z6612 u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4351,(R Z7773 u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1497 93),(R Z5346 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2449 64),Z6094,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3357,Z6890,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4616,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1763 u106 106),Z5502,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2602 113),Z6242,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3614,(R Z7060 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R (R Z7335 u88 88) u104 104),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),Z5116,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u42 Z2139 42),Z5742,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z2836 u103 103),(R Z6488 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z332 72),Z4231,(R Z7597 u104 104),(R u72 Z332 72)⟩,⟨Z1355,(R Z5239 u103 103),Z1355,Z1355⟩,⟨(R u109 Z2317 109),Z5990,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6660,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4408 u56 56),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5391 u20 20) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6134,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,(R Z6947 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z922,Z4686,Z922,Z922⟩,⟨(R u100 Z1858 100),(R Z5538 u56 56),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z6274,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩,⟨Z3671,(R Z7112 u88 88),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,Z7175,(R u65 Z20 65)⟩,⟨(R Z986 u91 91),Z4731,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1931,(R Z5582 u56 56),Z1931,Z1931⟩,⟨(R u113 Z2720 113),Z6386,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u100 Z183 100),Z4138,Z7494,(R u100 Z183 100)⟩,⟨Z1191,(R Z5166 u103 103),Z1191,Z1191⟩,⟨Z2205,(R Z5823 u103 103),Z2205,Z2205⟩,⟨(R u42 Z2952 42),Z6542,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z4270 u20 20),(R Z7668 u88 88),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u27 (R u12 Z1416 12) 27),(R Z5290 u103 103),(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u45 Z2339 45),Z6034,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3258 u128 128),Z6753,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z710 80),Z4467,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1569 29),Z5432,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),(R Z6186 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,Z6983,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R Z7219 u104 104),(R u1 Z37 1)⟩,⟨Z1042,(R Z5075 u20 20),Z1042,Z1042⟩,⟨(R Z1971 u104 104),(R Z5627 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2772,Z6430,Z2772,Z2772⟩⟩,⟨⟨(R Z268 u8 8),(R Z4174 u56 56),Z7518,(R Z268 u8 8)⟩,⟨(R u29 (R u27 Z1267 27) 29),(R Z5194 u20 20),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2237,(R Z5864 u56 56),Z2237,Z2237⟩,⟨(R u27 Z3017 27),Z6582,(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨(R u27 (R u12 Z515 12) 27),(R Z4310 u20 20),Z7738,(R u27 (R u12 Z515 12) 27)⟩,⟨(R u93 Z1485 93),(R Z5322 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2396 45),(R Z6070 u104 104),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3320,Z6849,Z3320,Z3320⟩⟩,⟨⟨Z767,Z4550,Z767,Z767⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),Z6208,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3574,Z7022,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R Z7266 u104 104),(R u65 Z69 65)⟩,⟨Z1109,(R Z5098 u56 56),Z1109,Z1109⟩,⟨Z2003,Z5720,Z2003,Z2003⟩,⟨(R Z2808 u56 56),(R (R Z6464 u88 88) u104 104),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z293,Z4202,Z7553,Z293⟩,⟨Z1335,(R Z5218 u56 56),Z1335,Z1335⟩,⟨(R u45 Z2299 45),Z5962,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3092 124),(R Z6622 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z564 u91 91),Z4367,Z7789,(R Z564 u91 91)⟩,⟨(R u29 Z1501 29),(R Z5351 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2474 80),Z6103,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u36 36),Z5510,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2612 113),Z6250,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3619,Z7085,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,Z7346,(R u65 Z116 65)⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨(R u42 Z2150 42),(R Z5748 u56 56),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2867,Z6500,Z2867,Z2867⟩⟩,⟨⟨(R Z352 u103 103),(R Z4238 u56 56),Z7612,(R Z352 u103 103)⟩,⟨Z1359,Z5245,Z1359,Z1359⟩,⟨(R u109 Z2321 109),(R Z5998 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6674,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z618,Z4426,Z618,Z618⟩,⟨(R u93 Z1532 93),(R Z5403 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z6142,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,Z6953,Z3463,Z3463⟩⟩,⟨⟨Z926,Z4691,Z926,Z926⟩,⟨(R (R u100 Z1865 100) u104 104),Z5554,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6282,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,⟨Z3682,Z7122,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7180 u104 104),(R u65 Z24 65)⟩,⟨Z1019,Z5059,Z1019,Z1019⟩,⟨Z1940,(R Z5600 u103 103),Z1940,Z1940⟩,⟨Z2742,Z6406,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z201 1),Z4148,(R Z7502 u88 88),(R u1 Z201 1)⟩,⟨(R Z1195 u88 88),(R Z5171 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2211,(R (R Z5828 u56 56) u103 103),Z2211,Z2211⟩,⟨(R Z2968 u60 60),Z6552,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R (R Z4281 u20 20) u103 103),(R Z7689 u104 104),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u124 Z1452 124),Z5301,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2363 109),Z6040,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,Z6768,Z3263,Z3263⟩⟩,⟨⟨Z722,(R Z4523 u103 103),Z722,Z722⟩,⟨(R u93 Z1593 93),(R Z5439 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z6190,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3542,Z6992,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3797,(R Z7233 u88 88),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z5082 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z5638,Z1975,Z1975⟩,⟨Z2776,Z6438,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z276 72),Z4183,Z7525,(R u72 Z276 72)⟩,⟨(R Z1304 u91 91),(R (R Z5200 u20 20) u103 103),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2241,Z5874,Z2241,Z2241⟩,⟨(R u124 Z3026 124),Z6590,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4326,(R Z7744 u104 104),(R u27 (R u12 Z520 12) 27)⟩,⟨(R u93 Z1489 93),(R Z5331 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6078,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,(R Z6861 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z807 80),(R Z4592 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6214,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,Z7042,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R Z7308 u88 88),Z88⟩,⟨Z1117,Z5104,Z1117,Z1117⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R Z5726 u103 103),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨Z2817,(R Z6472 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z319,Z4210,(R (R Z7570 u88 88) u104 104),Z319⟩,⟨Z1344,Z5224,Z1344,Z1344⟩,⟨(R u45 Z2306 45),Z5968,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6634,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u12 Z573 12),Z4379,(R Z7805 u104 104),(R u12 Z573 12)⟩,⟨(R u29 Z1505 29),(R Z5368 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),Z6115,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3433,Z6901,Z3433,Z3433⟩⟩,⟨⟨Z900,(R Z4643 u103 103),Z900,Z900⟩,⟨(R u100 Z1800 100),Z5516,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2616 113),Z6258,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,Z7089,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3889,Z7351,(R u65 Z126 65)⟩,⟨Z1154,Z5139,Z1154,Z1154⟩,⟨(R u42 Z2156 42),(R Z5794 u103 103),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6510,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4246,(R Z7643 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1369 27),Z5262,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u109 Z2326 109),Z6006,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3170 64),Z6681,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4436,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1536 93),(R (R Z5408 u20 20) u56 56),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),Z6152,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,(R Z6963 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z931,(R Z4696 u56 56),Z931,Z931⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5560 u103 103),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u124 Z2669 124),(R Z6356 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3691,Z7131,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R Z7145 u104 104),(R u1 Z4 1)⟩,⟨(R Z959 u20 20),(R Z4714 u56 56),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1905 109),Z5572,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,(R Z6369 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z139,Z4124,(R Z7371 u104 104),Z139⟩,⟨Z1165,Z5146,Z1165,Z1165⟩,⟨(R u42 Z2161 42),Z5806,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u113 Z2921 113),Z6520,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4252,(R (R Z7652 u88 88) u104 104),(R u65 Z440 65)⟩,⟨(R u27 Z1381 27),(R Z5277 u103 103),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2332 45),Z6016,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),Z6692,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4450,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5417 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),Z6170,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,(R Z6972 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7203 u88 88),(R u65 Z29 65)⟩,⟨Z1030,Z5067,Z1030,Z1030⟩,⟨Z1949,Z5607,Z1949,Z1949⟩,⟨Z2762,Z6416,Z2762,Z2762⟩⟩,⟨⟨Z244,(R Z4159 u103 103),(R Z7507 u88 88),Z244⟩,⟨Z1203,(R Z5183 u56 56),Z1203,Z1203⟩,⟨Z2224,(R Z5837 u103 103),Z2224,Z2224⟩,⟨(R u124 Z2985 124),Z6564,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4296 u20 20),(R Z7706 u104 104),(R Z506 u76 76)⟩,⟨(R u29 Z1470 29),(R Z5308 u56 56),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),(R Z6056 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),(R Z6810 u104 104),(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4535,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u64 Z1621 64),Z5458,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2551 113),Z6196,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3551,Z7003,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3809,Z7243,(R u65 Z62 65)⟩,⟨Z1091,Z5088,Z1091,Z1091⟩,⟨Z1984,Z5645,Z1984,Z1984⟩,⟨Z2781,(R Z6451 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z285 72),(R Z4190 u20 20),(R Z7539 u104 104),(R u72 Z285 72)⟩,⟨Z1326,(R Z5207 u20 20),Z1326,Z1326⟩,⟨(R u42 (R u12 Z2255 12) 42),Z5935,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R Z3051 u91 91),(R Z6606 u104 104),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z551,(R Z4340 u103 103),Z7761,Z551⟩,⟨(R u93 Z1494 93),(R Z5339 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6088,Z2435,Z2435⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4608 u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1735 u36 36),Z5498,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2589 49),Z6224,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3596,(R Z7056 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R Z7332 u88 88),(R u1 Z99 1)⟩,⟨Z1139,(R Z5111 u56 56),Z1139,Z1139⟩,⟨(R u109 Z2121 109),Z5738,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,(R Z6482 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z325 u8 8),(R Z4223 u103 103),Z7590,(R Z325 u8 8)⟩,⟨Z1350,Z5234,Z1350,Z1350⟩,⟨(R u109 Z2314 109),(R Z5984 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6654,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4392 u103 103),Z7844,(R u12 Z581 12)⟩,⟨(R u29 Z1510 29),(R (R Z5386 u20 20) u56 56),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2499 49),Z6126,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3452,Z6918,Z3452,Z3452⟩⟩,⟨⟨Z908,(R Z4678 u56 56),Z908,Z908⟩,⟨(R u100 Z1852 100),(R Z5534 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6267,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3645,(R Z7107 u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,Z7152,(R u1 Z11 1)⟩,⟨(R Z983 u91 91),(R Z4719 u56 56),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1925,(R Z5577 u56 56),Z1925,Z1925⟩,⟨(R u113 Z2713 113),Z6374,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z4134,Z7491,(R u100 (R u72 Z174 72) 100)⟩,⟨Z1174,(R Z5161 u56 56),Z1174,Z1174⟩,⟨Z2197,(R Z5812 u56 56),Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z6536,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,(R Z4260 u20 20),(R (R Z7661 u88 88) u104 104),Z455⟩,⟨(R u27 Z1385 27),Z5284,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z6024,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨(R u64 Z3216 64),Z6748,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z696,Z4462,Z696,Z696⟩,⟨(R u29 (R u27 Z1566 27) 29),Z5426,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨Z2522,Z6182,Z2522,Z2522⟩,⟨Z3506,(R Z6976 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7208,(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),Z5072,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,Z5623,Z1967,Z1967⟩,⟨Z2769,Z6424,Z2769,Z2769⟩⟩,⟨⟨Z265,Z4168,Z7513,Z265⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5189 u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2233,(R Z5858 u56 56),Z2233,Z2233⟩,⟨Z2999,Z6578,Z2999,Z2999⟩⟩,⟨⟨(R Z510 u106 106),(R Z4306 u20 20),(R Z7733 u104 104),(R Z510 u106 106)⟩,⟨(R u29 Z1477 29),(R Z5318 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),Z6064,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3317,Z6841,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z756 80),Z4546,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1644 80),Z5463,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2555 113),(R Z6202 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3569,(R Z7011 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,Z7253,(R u65 Z66 65)⟩,⟨Z1101,(R Z5094 u103 103),Z1101,Z1101⟩,⟨Z1998,Z5652,Z1998,Z1998⟩,⟨Z2787,(R Z6458 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z289 72),Z4196,(R Z7543 u104 104),(R u72 Z289 72)⟩,⟨Z1330,(R Z5214 u103 103),Z1330,Z1330⟩,⟨(R u124 (R u100 Z2285 100) 124),Z5956,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u124 Z3086 124),(R Z6614 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R Z4354 u56 56),(R Z7774 u104 104),(R (R Z561 u76 76) u91 91)⟩,⟨(R u93 Z1498 93),(R Z5347 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u64 Z2452 64),Z6096,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3359,Z6891,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4618,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,(R Z5504 u56 56),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6244,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3615,Z7082,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R Z7337 u88 88),(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),Z5118,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u42 Z2144 42),(R Z5743 u56 56),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z2837 u103 103),Z6494,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z334 72),Z4232,Z7598,(R u72 Z334 72)⟩,⟨Z1356,Z5241,Z1356,Z1356⟩,⟨(R u109 Z2318 109),Z5992,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6662,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4414,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5392 u20 20) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z6136,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,Z6948,Z3458,Z3458⟩⟩,⟨⟨Z923,Z4687,Z923,Z923⟩,⟨(R u100 Z1859 100),Z5540,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z6276,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩,⟨Z3672,(R Z7114 u88 88),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7176 u88 88),(R u65 Z21 65)⟩,⟨(R Z988 u91 91),Z4732,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1935,(R Z5583 u56 56),Z1935,Z1935⟩,⟨(R u113 Z2726 113),Z6394,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z4139,Z7495,(R u100 (R u72 Z186 72) 100)⟩,⟨Z1192,(R Z5167 u103 103),Z1192,Z1192⟩,⟨Z2206,(R (R Z5824 u56 56) u103 103),Z2206,Z2206⟩,⟨(R u42 Z2956 42),Z6546,(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4272 u20 20),(R Z7674 u88 88),(R u42 Z466 42)⟩,⟨(R u27 (R u12 Z1419 12) 27),(R Z5291 u103 103),(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u109 Z2357 109),Z6035,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3259 u128 128),(R Z6756 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z711 80),Z4468,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1581 93),Z5434,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),(R Z6187 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3536,(R Z6984 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z7221,(R u1 Z38 1)⟩,⟨(R u29 Z1044 29),(R Z5077 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1972 u104 104),(R (R Z5628 u56 56) u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2773,Z6432,Z2773,Z2773⟩⟩,⟨⟨(R Z269 u8 8),(R Z4175 u56 56),Z7522,(R Z269 u8 8)⟩,⟨(R u93 Z1286 93),(R Z5195 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,(R Z5865 u56 56),Z2238,Z2238⟩,⟨(R u27 Z3018 27),Z6584,(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4312 u20 20),Z7739,(R u12 Z517 12)⟩,⟨(R u93 Z1486 93),(R (R Z5323 u20 20) u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),(R Z6072 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3325,Z6850,Z3325,Z3325⟩⟩,⟨⟨Z776,Z4551,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5477 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6209,Z2575,Z2575⟩,⟨Z3575,Z7023,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3843,Z7272,(R u65 Z70 65)⟩,⟨Z1111,Z5100,Z1111,Z1111⟩,⟨Z2032,(R Z5721 u56 56),Z2032,Z2032⟩,⟨(R Z2809 u56 56),(R Z6466 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z298,Z4203,Z7554,Z298⟩,⟨Z1336,Z5220,Z1336,Z1336⟩,⟨(R u45 Z2300 45),Z5963,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3093 124),(R Z6624 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4370,(R Z7797 u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1502 29),(R Z5364 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6106,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4631 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u36 36),Z5512,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2613 113),Z6251,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3620,Z7086,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,Z7347,(R u65 Z117 65)⟩,⟨Z1149,(R Z5123 u56 56),Z1149,Z1149⟩,⟨(R u42 Z2151 42),(R Z5749 u56 56),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6502 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4239 u56 56),Z7625,(R u72 Z380 72)⟩,⟨(R u27 Z1362 27),Z5246,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2323 109),(R Z6000 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6676,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4427,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5404 u20 20) u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z6146,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,Z6960,Z3464,Z3464⟩⟩,⟨⟨Z927,Z4692,Z927,Z927⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5555 u56 56),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u124 Z2665 124),Z6288,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3684,Z7128,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z7181,(R u65 Z25 65)⟩,⟨Z1023,Z5060,Z1023,Z1023⟩,⟨Z1941,Z5602,Z1941,Z1941⟩,⟨Z2743,Z6408,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z206 1),Z4154,(R Z7503 u88 88),(R u1 Z206 1)⟩,⟨(R Z1196 u88 88),Z5178,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2212,(R Z5830 u103 103),Z2212,Z2212⟩,⟨(R u124 Z2973 124),Z6554,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z4282 u20 20) u103 103),Z7691,(R u42 (R u12 Z475 12) 42)⟩,⟨(R u124 Z1454 124),Z5302,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2364 109),Z6046,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3267 64),(R Z6771 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z724,(R Z4524 u103 103),Z724,Z724⟩,⟨(R u93 Z1594 93),Z5441,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z6191,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3545,Z6995,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R Z7234 u88 88),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z5083 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1976 u104 104),(R Z5639 u56 56),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2777,Z6440,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z277 72),Z4184,(R Z7531 u104 104),(R u72 Z277 72)⟩,⟨Z1307,(R Z5202 u20 20),Z1307,Z1307⟩,⟨Z2242,Z5875,Z2242,Z2242⟩,⟨(R u124 Z3028 124),Z6592,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4328,Z7748,(R u27 (R u12 Z522 12) 27)⟩,⟨(R u93 Z1490 93),(R (R Z5332 u20 20) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6080,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3333,Z6863,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4599,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5487 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6215,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,Z7043,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3856,Z7311,(R u1 Z89 1)⟩,⟨Z1119,Z5106,Z1119,Z1119⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R Z5727 u103 103),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨Z2818,(R Z6474 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z320,Z4211,Z7578,Z320⟩,⟨Z1345,Z5226,Z1345,Z1345⟩,⟨(R u45 Z2308 45),Z5974,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6636,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u12 Z574 12),Z4380,(R Z7806 u104 104),(R u12 Z574 12)⟩,⟨(R u29 Z1506 29),(R (R Z5369 u20 20) u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),Z6118,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3434,Z6904,Z3434,Z3434⟩⟩,⟨⟨(R Z904 u20 20),(R Z4644 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1817 u103 103),(R Z5517 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6260,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,Z7091,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3890,Z7353,(R u65 Z127 65)⟩,⟨Z1155,(R Z5140 u103 103),Z1155,Z1155⟩,⟨(R u42 Z2157 42),(R Z5795 u103 103),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6512,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4247,(R (R Z7644 u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u27 Z1370 27),Z5263,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u109 Z2328 109),Z6008,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3171 64),Z6682,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4438 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1552,(R Z5410 u20 20),Z1552,Z1552⟩,⟨(R u113 Z2514 113),Z6154,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z6965,Z3489,Z3489⟩⟩,⟨⟨Z932,Z4702,Z932,Z932⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5561 u103 103),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6358,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,⟨Z3694,Z7132,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R Z7146 u104 104),(R u1 Z6 1)⟩,⟨Z968,(R Z4715 u56 56),Z968,Z968⟩,⟨(R u109 Z1906 109),(R Z5573 u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R Z6370 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z141,(R Z4126 u20 20),(R Z7375 u104 104),Z141⟩,⟨Z1167,Z5147,Z1167,Z1167⟩,⟨(R u42 Z2162 42),(R Z5807 u56 56),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u113 Z2927 113),Z6522,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4254 u20 20),(R Z7654 u88 88),(R u65 Z441 65)⟩,⟨(R u27 Z1382 27),Z5279,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2333 45),Z6018,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3208 u128 128),Z6694,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4451,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1557 29),Z5420,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z6171,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R Z6973 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,Z7204,(R u65 Z30 65)⟩,⟨Z1031,Z5068,Z1031,Z1031⟩,⟨Z1956,Z5619,Z1956,Z1956⟩,⟨Z2763,(R Z6418 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z247,(R Z4160 u103 103),(R Z7508 u88 88),Z247⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5185,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2225,(R Z5853 u56 56),Z2225,Z2225⟩,⟨(R u124 Z2987 124),(R Z6570 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4297 u20 20) u56 56),(R Z7708 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1472 29),(R Z5309 u56 56),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2384 45),Z6058,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),(R Z6824 u88 88),(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4538 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1624 64),Z5459,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2552 113),Z6197,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3563,Z7005,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,Z7246,(R u65 Z63 65)⟩,⟨Z1095,Z5089,Z1095,Z1095⟩,⟨Z1987,Z5646,Z1987,Z1987⟩,⟨Z2782,(R Z6452 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z286 72),(R Z4192 u20 20),(R Z7540 u104 104),(R u72 Z286 72)⟩,⟨Z1327,Z5209,Z1327,Z1327⟩,⟨(R u100 Z2273 100),Z5938,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u124 Z3080 124),(R Z6608 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z556,Z4349,(R Z7769 u104 104),Z556⟩,⟨(R u93 Z1495 93),(R Z5341 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u64 Z2441 64),Z6090,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3352,Z6888,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z819 80),Z4614,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u100 Z1750 100),(R Z5499 u56 56),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2590 49),Z6228,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3601,Z7057,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z7333 u88 88),(R u1 Z100 1)⟩,⟨Z1140,Z5113,Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R Z5739 u56 56),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2834 u103 103),(R Z6484 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4224 u103 103),Z7591,(R u72 Z328 72)⟩,⟨Z1353,Z5236,Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z5986,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z6656,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z585 12),Z4402,Z7846,(R u12 Z585 12)⟩,⟨Z1526,(R Z5388 u20 20),Z1526,Z1526⟩,⟨(R u49 Z2500 49),Z6130,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3454,Z6923,Z3454,Z3454⟩⟩,⟨⟨Z920,(R Z4679 u56 56),Z920,Z920⟩,⟨(R u100 Z1853 100),Z5536,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6270,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,⟨Z3649,(R Z7108 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7154,(R u1 Z18 1)⟩,⟨(R Z984 u91 91),(R Z4720 u56 56),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1928,Z5579,Z1928,Z1928⟩,⟨(R u113 Z2714 113),Z6378,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4135,Z7492,(R u72 Z179 72)⟩,⟨Z1186,Z5163,Z1186,Z1186⟩,⟨Z2198,(R Z5813 u56 56),Z2198,Z2198⟩,⟨Z2942,(R Z6538 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z459,(R Z4262 u20 20),(R (R Z7663 u88 88) u104 104),Z459⟩,⟨Z1413,(R Z5286 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6030,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,Z6750,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z708 80),Z4463,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),(R Z5427 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z6184,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3527,(R Z6979 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z7216,Z35⟩,⟨(R Z1040 u88 88),(R Z5073 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1968,Z5624,Z1968,Z1968⟩,⟨Z2770,Z6426,Z2770,Z2770⟩⟩,⟨⟨Z266,Z4170,(R Z7514 u104 104),Z266⟩,⟨Z1254,Z5192,Z1254,Z1254⟩,⟨Z2235,(R Z5859 u56 56),Z2235,Z2235⟩,⟨Z3011,Z6579,Z3011,Z3011⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4307 u20 20),Z7734,(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1483 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z6066,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,Z6842,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z757 80),Z4547,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5473 u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2556 113),(R Z6204 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3570,(R Z7014 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R Z7257 u104 104),(R u65 Z67 65)⟩,⟨Z1107,Z5096,Z1107,Z1107⟩,⟨Z1999,(R Z5717 u103 103),Z1999,Z1999⟩,⟨Z2801,(R Z6460 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z290,Z4198,(R Z7544 u104 104),Z290⟩,⟨Z1331,Z5216,Z1331,Z1331⟩,⟨(R u45 Z2297 45),Z5958,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3087 124),(R Z6616 u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4356 u56 56),Z7776,(R (R Z562 u76 76) u91 91)⟩,⟨(R u93 Z1499 93),(R (R Z5348 u20 20) u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2457 u16 16),Z6101,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,Z6892,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4619,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R Z5505 u56 56),Z1782,Z1782⟩,⟨(R u113 Z2604 113),(R Z6246 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3616,(R Z7083 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,Z7344,(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),(R Z5119 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u42 Z2145 42),Z5745,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z2838 u103 103),Z6496,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z340,Z4234,(R Z7605 u104 104),Z340⟩,⟨Z1357,Z5242,Z1357,Z1357⟩,⟨(R u109 Z2319 109),Z5994,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6664,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4415,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1530 93),(R (R (R Z5393 u20 20) u56 56) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),(R Z6138 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,Z6950,Z3460,Z3460⟩⟩,⟨⟨Z924,Z4688,Z924,Z924⟩,⟨(R u100 Z1860 100),Z5541,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u124 Z2659 124),Z6278,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3675,Z7118,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7177,(R u65 Z22 65)⟩,⟨Z1017,(R Z5057 u20 20),Z1017,Z1017⟩,⟨Z1936,Z5586,Z1936,Z1936⟩,⟨Z2731,(R Z6402 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z194,Z4146,Z7497,Z194⟩,⟨Z1193,(R (R Z5168 u56 56) u103 103),Z1193,Z1193⟩,⟨Z2209,(R Z5826 u103 103),Z2209,Z2209⟩,⟨(R u42 Z2965 42),Z6548,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4278 u20 20),(R Z7680 u88 88),(R u12 Z471 12)⟩,⟨(R u12 Z1425 12),Z5298,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2358 109),Z6036,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3260 u128 128),Z6757,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z712 80),Z4520,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1582 93),Z5437,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),(R Z6188 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3538,Z6986,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R Z7227 u88 88),(R u1 Z39 1)⟩,⟨(R u29 Z1056 29),(R Z5079 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1973 u104 104),(R Z5630 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2774,Z6434,Z2774,Z2774⟩⟩,⟨⟨(R Z270 u8 8),(R Z4176 u56 56),(R Z7523 u104 104),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5197 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,Z5868,Z2239,Z2239⟩,⟨(R u27 Z3019 27),Z6586,(R u27 Z3019 27),(R u27 Z3019 27)⟩⟩,⟨⟨(R u27 (R u12 Z518 12) 27),Z4314,(R Z7741 u104 104),(R u27 (R u12 Z518 12) 27)⟩,⟨(R u93 Z1487 93),(R Z5325 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z6074,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3326,(R Z6856 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4552,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5480,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6210,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,Z7029,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3848,Z7285,(R u65 Z71 65)⟩,⟨Z1112,Z5101,Z1112,Z1112⟩,⟨(R (R Z2052 u8 8) u36 36),Z5723,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R Z2810 u56 56),(R Z6468 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z300,Z4204,Z7559,Z300⟩,⟨Z1341,Z5221,Z1341,Z1341⟩,⟨(R u45 Z2302 45),Z5964,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3094 124),Z6630,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4371,(R Z7799 u104 104),(R u12 Z568 12)⟩,⟨(R u29 Z1503 29),(R (R Z5365 u20 20) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),Z6113,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4635 u56 56) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5513 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2614 113),Z6254,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3632,(R Z7087 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,Z7348,(R u65 Z118 65)⟩,⟨Z1151,Z5125,Z1151,Z1151⟩,⟨(R u42 Z2152 42),Z5752,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6504 u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4240 u56 56),(R Z7633 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1364 27),Z5259,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u109 Z2324 109),Z6002,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z6678,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4428,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5406 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),Z6148,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,Z6961,Z3465,Z3465⟩⟩,⟨⟨Z928,(R Z4694 u56 56),Z928,Z928⟩,⟨(R (R u100 Z1867 100) u104 104),Z5557,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2666 100),Z6350,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3689,(R Z7129 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,Z7185,(R u65 Z26 65)⟩,⟨Z1024,Z5062,Z1024,Z1024⟩,⟨Z1943,Z5603,Z1943,Z1943⟩,⟨Z2754,Z6410,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),Z4155,(R (R Z7504 u88 88) u104 104),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R Z5179 u56 56),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2214,(R Z5831 u103 103),Z2214,Z2214⟩,⟨(R u124 Z2976 124),Z6556,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4284 u20 20) u103 103),Z7693,(R u42 Z478 42)⟩,⟨(R u124 Z1457 124),(R Z5303 u56 56),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2365 109),Z6050,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3268 64),Z6772,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z741,Z4531,Z741,Z741⟩,⟨(R u93 Z1595 93),Z5442,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),Z6192,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3546,Z6997,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R Z7240 u104 104),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R (R Z5084 u20 20) u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1978,Z5641,Z1978,Z1978⟩,⟨Z2778,Z6442,Z2778,Z2778⟩⟩,⟨⟨Z281,Z4186,Z7532,Z281⟩,⟨Z1316,(R Z5203 u20 20),Z1316,Z1316⟩,⟨(R u42 Z2243 42),Z5886,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 Z3030 124),Z6594,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u27 Z524 27),Z4334,Z7750,(R u27 Z524 27)⟩,⟨(R u93 Z1491 93),(R Z5334 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6082,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,Z6876,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4600,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5494,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6216,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3593,(R Z7045 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R Z7312 u104 104),(R u1 Z90 1)⟩,⟨Z1120,(R Z5107 u103 103),Z1120,Z1120⟩,⟨Z2083,(R (R Z5728 u56 56) u103 103),Z2083,Z2083⟩,⟨Z2820,(R Z6476 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z321 u8 8),Z4212,(R Z7580 u104 104),(R Z321 u8 8)⟩,⟨Z1347,Z5230,Z1347,Z1347⟩,⟨(R u45 Z2310 45),Z5978,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6638,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u12 Z575 12),Z4386,(R Z7810 u104 104),(R u12 Z575 12)⟩,⟨(R u29 Z1507 29),(R Z5371 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2494 49),Z6120,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3437,(R Z6905 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z905 u20 20),(R Z4647 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u100 Z1846 100),Z5519,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2626,(R Z6261 u104 104),Z2626,Z2626⟩,⟨Z3641,Z7092,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3892,(R Z7354 u104 104),(R u65 Z128 65)⟩,⟨Z1158,Z5142,Z1158,Z1158⟩,⟨(R u42 Z2158 42),Z5802,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6514,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z406,Z4248,(R Z7646 u88 88),Z406⟩,⟨(R u27 Z1374 27),(R Z5264 u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2329,Z6010,Z2329,Z2329⟩,⟨Z3183,Z6683,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4439 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R Z5411 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z6966,Z3491,Z3491⟩⟩,⟨⟨Z933,Z4703,Z933,Z933⟩,⟨Z1871,(R (R Z5562 u56 56) u103 103),Z1871,Z1871⟩,⟨(R u124 Z2672 124),Z6362,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3707,Z7133,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,(R Z7149 u104 104),(R u1 Z7 1)⟩,⟨Z969,(R Z4716 u56 56),Z969,Z969⟩,⟨(R Z1920 u103 103),Z5575,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2705,(R Z6371 u104 104),Z2705,Z2705⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z4128 u20 20),Z7390,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1169,Z5159,Z1169,Z1169⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6526,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4256 u20 20),(R Z7656 u88 88),(R u65 Z446 65)⟩,⟨(R u27 Z1383 27),(R Z5281 u56 56),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6020,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3209,Z6696,Z3209,Z3209⟩⟩,⟨⟨(R Z694 u16 16),(R Z4454 u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5422,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u113 Z2520 113),Z6172,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3501,(R (R Z6974 u88 88) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7206,(R u65 Z31 65)⟩,⟨(R Z1036 u88 88),(R Z5069 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1957,Z5620,Z1957,Z1957⟩,⟨Z2764,(R Z6420 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z255,Z4166,(R Z7509 u88 88),Z255⟩,⟨(R (R Z1225 u8 8) u56 56),Z5186,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨Z2990,(R Z6572 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4298 u20 20) u56 56),Z7719,(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1473 29),Z5312,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),Z6060,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),(R Z6831 u104 104),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨Z750,(R Z4539 u56 56),Z750,Z750⟩,⟨(R Z1627 u16 16),(R Z5460 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2553 113),Z6198,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3564,(R Z7009 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,Z7248,(R u65 Z64 65)⟩,⟨Z1096,Z5091,Z1096,Z1096⟩,⟨Z1990,(R Z5648 u56 56),Z1990,Z1990⟩,⟨Z2783,(R Z6454 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z287 72),Z4194,(R Z7541 u104 104),(R u72 Z287 72)⟩,⟨Z1328,Z5211,Z1328,Z1328⟩,⟨(R u124 Z2274 124),Z5942,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3081 124),(R Z6610 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4350,(R Z7770 u104 104),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1496 93),(R Z5343 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u64 Z2443 64),Z6092,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3353,(R Z6889 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4615,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u100 Z1751 100),Z5501,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2591 49),Z6238,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3613,Z7058,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R Z7334 u88 88),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),Z5114,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2133 u106 106),Z5741,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2835,(R Z6486 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z329 72),Z4230,Z7594,(R u72 Z329 72)⟩,⟨Z1354,Z5238,Z1354,Z1354⟩,⟨(R u109 Z2316 109),Z5988,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6658,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4403,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5389 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2502 49),Z6132,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3455,Z6946,Z3455,Z3455⟩⟩,⟨⟨Z921,(R Z4680 u56 56),Z921,Z921⟩,⟨(R u100 Z1854 100),Z5537,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6272,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,⟨Z3651,(R (R Z7110 u88 88) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,Z7165,(R u65 Z19 65)⟩,⟨Z985,Z4730,Z985,Z985⟩,⟨Z1930,Z5580,Z1930,Z1930⟩,⟨(R u113 Z2719 113),Z6382,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z4136,(R Z7493 u104 104),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1187,Z5164,Z1187,Z1187⟩,⟨Z2199,Z5816,Z2199,Z2199⟩,⟨Z2946,(R Z6540 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z462 12),(R Z4264 u20 20),(R (R Z7664 u88 88) u104 104),(R u12 Z462 12)⟩,⟨(R u27 Z1414 27),(R (R Z5288 u56 56) u103 103),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2338 45),Z6032,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3254,(R Z6752 u88 88),Z3254,Z3254⟩⟩,⟨⟨(R u80 Z709 80),Z4466,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1568 29),Z5429,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R Z6185 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z6982,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,Z7217,(R u1 Z36 1)⟩,⟨(R Z1041 u88 88),(R Z5074 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1969,(R Z5626 u103 103),Z1969,Z1969⟩,⟨Z2771,Z6428,Z2771,Z2771⟩⟩,⟨⟨Z267,Z4171,Z7516,Z267⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5193 u20 20),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2236,Z5862,Z2236,Z2236⟩,⟨(R u27 Z3015 27),Z6580,(R u27 Z3015 27),(R u27 Z3015 27)⟩⟩,⟨⟨Z512,(R Z4308 u20 20),Z7735,Z512⟩,⟨(R u93 Z1484 93),(R Z5321 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6068,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R Z6848 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z758 80),Z4548,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6206,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z7016,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7265 u104 104),(R u65 Z68 65)⟩,⟨Z1108,Z5097,Z1108,Z1108⟩,⟨Z2001,Z5719,Z2001,Z2001⟩,⟨Z2807,(R (R Z6462 u88 88) u104 104),Z2807,Z2807⟩⟩,⟨⟨Z292,Z4199,Z7546,Z292⟩,⟨Z1333,Z5217,Z1333,Z1333⟩,⟨(R u45 Z2298 45),Z5960,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3088 124),(R Z6620 u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4362,Z7778,(R (R Z563 u76 76) u91 91)⟩,⟨Z1500,(R Z5350 u20 20),Z1500,Z1500⟩,⟨(R u80 Z2468 80),Z6102,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3375,(R Z6893 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u36 36),Z5508,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2605 113),(R Z6248 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,Z7084,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7345 u104 104),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),Z5121,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u42 Z2146 42),Z5746,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z2839 u103 103),Z6498,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z343,Z4235,(R Z7606 u104 104),Z343⟩,⟨Z1358,(R Z5243 u56 56),Z1358,Z1358⟩,⟨(R u109 Z2320 109),Z5996,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6668,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4418,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5395 u20 20) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6140 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,(R Z6951 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z925,Z4690,Z925,Z925⟩,⟨(R u100 Z1864 100),(R Z5551 u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2660 100),Z6280,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3680,(R Z7120 u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z7178,(R u65 Z23 65)⟩,⟨Z1018,Z5058,Z1018,Z1018⟩,⟨Z1937,Z5599,Z1937,Z1937⟩,⟨Z2734,(R Z6404 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),Z4147,(R Z7501 u88 88),(R u1 Z195 1)⟩,⟨Z1194,(R Z5170 u103 103),Z1194,Z1194⟩,⟨Z2210,(R Z5827 u103 103),Z2210,Z2210⟩,⟨(R u42 Z2966 42),Z6550,(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R Z4280 u20 20),Z7688,(R u42 (R u12 Z472 12) 42)⟩,⟨Z1450,(R Z5299 u56 56),Z1450,Z1450⟩,⟨(R u109 Z2359 109),Z6038,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3261 u128 128),Z6759,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4521 u103 103),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1583 93),Z5438,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),Z6189,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3540,Z6987,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R (R Z7230 u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),(R (R Z5080 u20 20) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1974 u104 104),(R Z5631 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2775,Z6436,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z275 72),Z4182,Z7524,(R u72 Z275 72)⟩,⟨(R u93 Z1299 93),(R Z5199 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,(R Z5871 u56 56),Z2240,Z2240⟩,⟨(R Z3020 u60 60),Z6588,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4316,(R Z7742 u104 104),(R u12 Z519 12)⟩,⟨(R u93 Z1488 93),(R Z5326 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6076,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3327,(R Z6860 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z806 80),(R Z4590 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5484 u56 56) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),Z6212,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3579,(R Z7041 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z87,Z3852,Z7307,Z87⟩,⟨Z1114,Z5102,Z1114,Z1114⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z5724,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨Z2815,(R Z6470 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z314,Z4209,(R Z7568 u88 88),Z314⟩,⟨Z1343,Z5222,Z1343,Z1343⟩,⟨(R u45 Z2304 45),Z5966,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3098 124),Z6632,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4378,(R Z7801 u104 104),(R u12 Z569 12)⟩,⟨(R u29 Z1504 29),(R Z5367 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),Z6114,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3432,Z6899,Z3432,Z3432⟩⟩,⟨⟨Z883,(R (R Z4636 u56 56) u103 103),Z883,Z883⟩,⟨(R u100 Z1799 100),Z5515,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2615 113),Z6256,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3633,Z7088,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3887,Z7350,(R u65 Z125 65)⟩,⟨Z1153,Z5126,Z1153,Z1153⟩,⟨(R u42 Z2154 42),(R (R Z5792 u56 56) u103 103),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6506,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4245,(R (R Z7635 u88 88) u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1368 27),(R Z5260 u103 103),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2325 109),Z6004,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3169 64),Z6680,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4435,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5407 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6150,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,Z6962,Z3467,Z3467⟩⟩,⟨⟨Z930,(R Z4695 u56 56),Z930,Z930⟩,⟨(R u100 Z1868 100),Z5558,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u124 (R u100 Z2668 100) 124),(R Z6354 u88 88),(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,⟨Z3690,Z7130,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,Z7186,(R u65 Z27 65)⟩,⟨Z1025,Z5064,Z1025,Z1025⟩,⟨Z1945,(R Z5604 u56 56),Z1945,Z1945⟩,⟨(R Z2755 u56 56),Z6412,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4156,(R Z7505 u88 88),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),Z5181,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2215,(R (R Z5833 u56 56) u103 103),Z2215,Z2215⟩,⟨Z2979,Z6558,Z2979,Z2979⟩⟩,⟨⟨Z491,(R Z4292 u20 20),(R Z7697 u104 104),Z491⟩,⟨(R (R Z1460 u76 76) u91 91),Z5305,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R Z2381 u106 106),Z6052,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R u64 Z3274 64),(R Z6794 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4532,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1604 u91 91),Z5455,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2549 113),Z6193,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3547,(R Z7001 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3806,Z7241,(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R Z5086 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1982,Z5642,Z1982,Z1982⟩,⟨Z2779,Z6444,Z2779,Z2779⟩⟩,⟨⟨Z283,Z4187,Z7533,Z283⟩,⟨Z1321,(R (R Z5204 u20 20) u56 56),Z1321,Z1321⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z5907 u88 88),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u124 Z3031 124),Z6596,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u27 Z528 27),Z4336,Z7754,(R u27 Z528 27)⟩,⟨(R u93 Z1492 93),(R Z5335 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6084,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3337,Z6884,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z813 80),Z4603,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1712,(R Z5495 u56 56),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6218,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3594,Z7047,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z7324 u104 104),(R u1 Z91 1)⟩,⟨Z1128,Z5109,Z1128,Z1128⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z5730 u103 103),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2822,(R Z6478 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R Z322 u8 8),Z4219,Z7588,(R Z322 u8 8)⟩,⟨Z1348,(R Z5231 u56 56),Z1348,Z1348⟩,⟨(R u45 Z2312 45),Z5980,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3102 124),Z6640,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4388,Z7825,(R u12 Z579 12)⟩,⟨(R u29 Z1508 29),(R Z5372 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),(R Z6122 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3439,Z6906,Z3439,Z3439⟩⟩,⟨⟨(R Z906 u20 20),(R Z4648 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u100 Z1847 100),Z5520,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2628,(R Z6262 u104 104),Z2628,Z2628⟩,⟨Z3642,Z7093,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4122,(R Z7362 u104 104),(R u65 Z129 65)⟩,⟨Z1160,Z5143,Z1160,Z1160⟩,⟨(R u42 Z2159 42),(R Z5803 u56 56),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2893,Z6516,Z2893,Z2893⟩⟩,⟨⟨(R u1 Z408 1),Z4250,(R Z7647 u88 88),(R u1 Z408 1)⟩,⟨(R u27 Z1375 27),Z5266,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6012,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨(R Z3205 u128 128),Z6684,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z671,Z4446,Z671,Z671⟩,⟨(R u29 (R u27 Z1554 27) 29),(R (R Z5413 u20 20) u56 56),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u113 Z2516 113),Z6162,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,Z6967,Z3495,Z3495⟩⟩,⟨⟨Z934,Z4706,Z934,Z934⟩,⟨(R u45 Z1873 45),(R Z5564 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u100 Z2673 100),Z6366,(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3708,(R Z7137 u104 104),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39140 ok39140)
