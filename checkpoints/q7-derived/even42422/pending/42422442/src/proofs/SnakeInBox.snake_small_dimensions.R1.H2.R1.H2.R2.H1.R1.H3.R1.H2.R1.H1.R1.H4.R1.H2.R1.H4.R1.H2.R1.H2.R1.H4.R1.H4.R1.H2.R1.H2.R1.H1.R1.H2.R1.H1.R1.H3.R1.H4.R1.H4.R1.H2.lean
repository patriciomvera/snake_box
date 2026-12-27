import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s20332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900803493592891416) (lf 57349) (lf 57349)) (node (lf 93091568025198314593337380) (lf 8560036922513145774088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 119311441649815) (lf 3162407)) (node (node (lf 663567) (lf 7379508371979579588652) (lf 663567) (lf 663567)) (node (lf 864792845495992472) (lf 936849882931986464) (lf 864792845495992472) (lf 864792845495992472)) (lf 1925349) (lf 3309933)) (node (node (lf 6510092321) (lf 7896161322331974303790) (lf 6510092321) (lf 6510092321)) (node (lf 118210990497927) (lf 9076870032243798425638) (lf 118210990497927) (lf 118210990497927)) (lf 16040960235) (lf 864786796906020910)) (node (node (lf 128104447385737) (lf 8855392024062220468288) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523106831) (lf 9076870070726705397868) (lf 44535523106831) (lf 44535523106831)) (lf 16443547861) (lf 1080976073842098252))) (node (node (node (lf 2617319431) (lf 6641602578033813061672) (lf 2617319431) (lf 2617319431)) (node (lf 34638307581975) (lf 8560181037701221892104) (lf 34638307581975) (lf 34638307581975)) (lf 123709622493385) (lf 3522881)) (node (node (lf 1745049) (lf 7896071249239915102252) (lf 1745049) (lf 1745049)) (node (lf 4362575917) (lf 1071971067906097184) (lf 4362575917) (lf 4362575917)) (lf 7315693605) (lf 3359103)) (node (node (lf 125906229502117) (lf 8855301945472603127860) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 9076861034940148318264) (lf 57729796874249) (lf 57729796874249)) (lf 16175177901) (lf 954862082686738484)) (node (node (lf 4094009381) (lf 8855401037858544992332) (lf 4094009381) (lf 4094009381)) (lf 5436448841) (lf 7986913385) (lf 1080981571400237142))) (node (node (node (lf 13356032135) (lf 8855247895680004816936) (lf 13356032135) (lf 13356032135)) (node (lf 7010591510958326464662) (lf 1107963581577822222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14899888330) (lf 3457357)) (node (node (lf 12282159251) (lf 8855446056262632734764) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 140753998102560) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7047274535) (lf 918817891968114712)) (node (node (lf 127005338427527) (lf 8265006136212335362102) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595131529) (lf 9076870048736472842308) (lf 128106595131529) (lf 128106595131529)) (lf 131957436235950) (lf 1080963977066709046)) (node (node (lf 131403384938639) (lf 135247849324571) (lf 131403384938639) (lf 131403384938639)) (lf 131956429430984) (lf 210014640521278) (lf 7822194189957278826520))) (node (node (node (lf 1663115) (lf 8265096200508301541416) (lf 1663115) (lf 1663115)) (node (lf 31339638497305) (lf 7674728322658879438870) (lf 31339638497305) (lf 31339638497305)) (lf 12986944728738600452128) (lf 3473755)) (node (node (lf 119307280507017) (lf 864786791201767470) (lf 119307280507017) (lf 119307280507017)) (node (lf 42336097181701) (lf 9076734923155465437220) (lf 42336097181701) (lf 42336097181701)) (lf 7584161865) (lf 1008913530189774888)) (node (node (lf 3825541157) (lf 7527172407557188288576) (lf 3825541157) (lf 3825541157)) (node (lf 1053954476615417994) (lf 1153049061915164752) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 141303419347177) (lf 1080969474624847936)) (node (node (lf 925741) (lf 9076473698983914684424) (lf 925741) (lf 925741)) (lf 16443416773) (lf 3211529) (lf 7527082313574408159256)))) (node (node (node (node (lf 1335431) (lf 7822338305145354944536) (lf 1335431) (lf 1335431)) (node (lf 12416622771) (lf 972878683709046792) (lf 12416622771) (lf 12416622771)) (lf 135804653068487) (lf 3326247)) (node (node (lf 663585) (lf 7896017206044386557996) (lf 663585) (lf 663585)) (node (lf 516157) (lf 891820483057057824) (lf 516157) (lf 516157)) (lf 1990887) (lf 3285391)) (node (node (lf 1351843) (lf 8855401021365870575662) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 8560172056890246201400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071986469458493610) (lf 1008901980485607470)) (node (node (lf 1044928033423917192) (lf 918844280381472840) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 100948774286038799349235726) (lf 2023543) (lf 123151745400899))) (node (node (node (lf 2617434119) (lf 8264916056523206393896) (lf 2617434119) (lf 2617434119)) (node (lf 101717107957927) (lf 8781587002582412951560) (lf 101717107957927) (lf 101717107957927)) (lf 8265118743802991411352) (lf 3227973)) (node (node (lf 1237015) (lf 8855337969871575646252) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 127557845188640) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 3473791)) (node (node (lf 1026919682631049378) (lf 8855355988668131672116) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 110514274869385) (lf 8560181070686570725444) (lf 110514274869385) (lf 110514274869385)) (lf 8855504637150434525356) (lf 1008905279020490804)) (node (node (lf 15906218155) (lf 1008923970718318670) (lf 15906218155) (lf 15906218155)) (lf 62128917192777) (lf 1693418338862825528) (lf 6641584554839210524696))) (node (node (node (lf 79791760605869319544422404) (lf 7527136365566029725736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9076653869361651826838) (lf 972891878251429902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1826911) (lf 3375445)) (node (node (lf 14429905047) (lf 7822230230848925761582) (lf 14429905047) (lf 14429905047)) (node (lf 17181450430) (lf 8560036937906308562980) (lf 17181450430) (lf 17181450430)) (lf 6912794663) (lf 954846689523949592)) (node (node (lf 8486322024707295297670) (lf 8855337975369133785142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769540) (lf 1153035867104346182) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584211053) (lf 918841539252813888)) (node (node (lf 1071961176664260750) (lf 140750642249755) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14430150867) (lf 17248952513) (lf 6641611576436974796824))) (node (node (node (lf 1679499) (lf 8855446054063609479208) (lf 1679499) (lf 1679499)) (node (lf 4362543129) (lf 972891878788300822) (lf 4362543129) (lf 4362543129)) (lf 1585320401323032608) (lf 3440993)) (node (node (lf 14564139161) (lf 8855301942174068244526) (lf 14564139161) (lf 14564139161)) (node (lf 117111747322053) (lf 140751985213476) (lf 117111747322053) (lf 117111747322053)) (lf 132506789404841) (lf 878301994438541356)) (node (node (lf 57728185999397) (lf 8855337980866691924032) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947140) (lf 1153056758496673872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1085498367919587536) (lf 109956397858883)) (node (node (lf 11216124835161132335144) (lf 936823494652723208) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 47834326425623) (lf 3457291) (lf 7084369463003828371480)))) (node (node (node (node (lf 1597579) (lf 963853888912998424) (lf 1597579) (lf 1597579)) (node (lf 12416622757) (lf 1153022668803866632) (lf 12416622757) (lf 12416622757)) (lf 9076770979996205891734) (lf 3391797)) (node (node (lf 1466515) (lf 7822239236948668891180) (lf 1466515) (lf 1466515)) (node (lf 516123) (lf 1071964470836232224) (lf 516123) (lf 516123)) (lf 1990851) (lf 3375481)) (node (node (lf 1351717) (lf 8264961099116549947444) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8560181064089500958776) (lf 57729259987013) (lf 57729259987013)) (lf 110016382146554406048989228) (lf 878301994975412276)) (node (node (lf 11745468587) (lf 8265105225299742343240) (lf 11745468587) (lf 11745468587)) (lf 53331750412365) (lf 7986667575) (lf 963886874261880899))) (node (node (node (lf 10134560903) (lf 7527055300772736909352) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669479) (lf 1108004264716713992) (lf 135802102669479) (lf 135802102669479)) (lf 1008925627771322520) (lf 3211591)) (node (node (lf 84023517546404981246148614) (lf 954857684640317484) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953575607) (lf 17181638688) (lf 12953575607) (lf 12953575607)) (lf 16443613413) (lf 878297595049787416)) (node (node (lf 88859811120682653817520134) (lf 8855392017465150701620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906183) (lf 8781587035567761784900) (lf 128107668906183) (lf 128107668906183)) (lf 7449731119) (lf 864791188510081078)) (node (node (lf 3154436111) (lf 8855446079352376918102) (lf 3154436111) (lf 3154436111)) (lf 123709085556937) (lf 17248985325) (lf 8264898033328603856920))) (node (node (node (lf 92369178402950) (lf 8265006128515753967656) (lf 92369178402950) (lf 92369178402950)) (node (lf 31339772813337) (lf 1108004265119367182) (lf 31339772813337) (lf 31339772813337)) (lf 6376054863) (lf 3408215)) (node (node (lf 31338296188951) (lf 7084369475098456277038) (lf 31338296188951) (lf 31338296188951)) (node (lf 614467) (lf 972885282657959972) (lf 614467) (lf 614467)) (lf 15638257831) (lf 1008889885857701912)) (node (node (lf 22542605918217) (lf 8855355989767643299894) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 140751985492038) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7584194665) (lf 954868685058244672)) (node (node (lf 385069) (lf 6789041405042750504968) (lf 385069) (lf 385069)) (lf 64327135158341) (lf 3187075) (lf 7527055291976643887128))) (node (node (node (lf 5301985295) (lf 7527055302971760164908) (lf 5301985295) (lf 5301985295)) (node (lf 101717107974297) (lf 9076861016248450646038) (lf 101717107974297) (lf 101717107974297)) (lf 140752589668568) (lf 3539297)) (node (node (lf 12751913102) (lf 918829986730311726) (lf 12751913102) (lf 12751913102)) (node (lf 1026932878649893058) (lf 972885282792177702) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1080992019110461640) (lf 900827139401121836)) (node (node (lf 57728185999369) (lf 8265060184905422045248) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980293) (lf 140753059381352) (lf 13758980293) (lf 13758980293)) (lf 16577880275) (lf 1080973874818842696)) (node (node (lf 12148170899) (lf 1107960283042938888) (lf 12148170899) (lf 12148170899)) (lf 12617996332616565440534) (lf 3424537) (lf 8855256894083166552088)))) (node (node (node (node (lf 4630585349) (lf 8265105198911463276568) (lf 4630585349) (lf 4630585349)) (node (lf 1098979476296319140) (lf 8560172030501967134728) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 119311441764553) (lf 3375425)) (node (node (lf 12147957907) (lf 7379562415175108132908) (lf 12147957907) (lf 12147957907)) (node (lf 1564843) (lf 118760543928352) (lf 1564843) (lf 1564843)) (lf 7852597349) (lf 3506553)) (node (node (lf 88255274414891845003001860) (lf 864790089736650804) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 1153035866164822072) (lf 57729259986953) (lf 57729259986953)) (lf 130307900154029) (lf 900818886352986164)) (node (node (lf 15772016811) (lf 1080976068271784012) (lf 15772016811) (lf 15772016811)) (lf 5436465225) (lf 135805928259766) (lf 1080980471888609364))) (node (node (node (lf 11208351879) (lf 8855220874082240544808) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418967) (lf 828740400520101902) (lf 135801968418967) (lf 135801968418967)) (lf 680011) (lf 3457353)) (node (node (lf 12282175639) (lf 7896161321232462676012) (lf 12282175639) (lf 12282175639)) (node (lf 1564855) (lf 1108015258624950304) (lf 1564855) (lf 1564855)) (lf 16443547813) (lf 864780748853870616)) (node (node (lf 100616656707719) (lf 7527136373262611120182) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035269) (lf 1071975471724216388) (lf 128107132035269) (lf 128107132035269)) (lf 131957436268774) (lf 963870381587324982)) (node (node (lf 96218744414351) (lf 107756703186971) (lf 96218744414351) (lf 96218744414351)) (lf 1080987069898653896) (lf 2097388) (lf 6715389545532692463640))) (node (node (node (lf 109962438312073) (lf 8265060171711282511912) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825655849) (lf 118757322391574) (lf 3825655849) (lf 3825655849)) (lf 1843423) (lf 3539287)) (node (node (lf 10268893321) (lf 8264961095818015064110) (lf 10268893321) (lf 10268893321)) (node (lf 1663171) (lf 8560226089090658467876) (lf 1663171) (lf 1663171)) (lf 16577781959) (lf 878296496611885096)) (node (node (lf 7046766631) (lf 8855392018564662329398) (lf 7046766631) (lf 7046766631)) (node (lf 7181279307) (lf 1062968273274765392) (lf 7181279307) (lf 7181279307)) (lf 132507192107217) (lf 963877535526600768)) (node (node (lf 925743) (lf 6789077433839769534472) (lf 925743) (lf 925743)) (lf 1531287651155091524) (lf 3449251) (lf 8264925054926368129048))) (node (node (node (lf 2214715401) (lf 8264925065921484406828) (lf 2214715401) (lf 2214715401)) (node (lf 106115288703129) (lf 1107975676205760544) (lf 106115288703129) (lf 106115288703129)) (lf 827427) (lf 3309929)) (node (node (lf 122058542596238) (lf 954858784151945262) (lf 122058542596238) (lf 122058542596238)) (node (lf 47834058006599) (lf 1044953871946678310) (lf 47834058006599) (lf 47834058006599)) (lf 1080992019110232232) (lf 1080958476085649452)) (node (node (lf 128105521160359) (lf 1008911876090347584) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906513101) (lf 1099009165458571374) (lf 15906513101) (lf 15906513101)) (lf 7852564533) (lf 954875284275494988)) (node (node (lf 16308920467) (lf 972867688592605192) (lf 16308920467) (lf 16308920467)) (lf 119311441748119) (lf 3195173) (lf 7822284261949826400280))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265042148516679974936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716799950966136882) (lf 7231952413996934955016) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 135804250415255) (lf 3211559)) (node (node (lf 270345) (lf 7527082324569524437036) (lf 270345) (lf 270345)) (node (lf 833265998702641304) (lf 118759604289568) (lf 833265998702641304) (lf 833265998702641304)) (lf 1990885) (lf 3342701)) (node (node (lf 1297089473536073752) (lf 8265096203806836424750) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1035945575462789314) (lf 7305793459875714990136) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906726091) (lf 864786790463569966)) (node (node (lf 128105521160329) (lf 8265105220901695832128) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556295) (lf 9076897092324469669996) (lf 61028197556295) (lf 61028197556295)) (lf 16443547829) (lf 116553870327875))) (node (node (node (lf 4764803079) (lf 7084324435803647606824) (lf 4764803079) (lf 4764803079)) (node (lf 65424633159703) (lf 8781541966586139164680) (lf 65424633159703) (lf 65424633159703)) (lf 123709622493337) (lf 3547567)) (node (node (lf 14295670937) (lf 8265006130714777223212) (lf 14295670937) (lf 14295670937)) (node (lf 4094074925) (lf 1098992666072973344) (lf 4094074925) (lf 4094074925)) (lf 7852564549) (lf 3383707)) (node (node (lf 810742502202319010) (lf 8265042163909842763828) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12101424440460528091144) (lf 9076897063737167347768) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 15906676941) (lf 954870335466537012)) (node (node (lf 7315234853) (lf 8855446073854818779212) (lf 7315234853) (lf 7315234853)) (lf 62128917192781) (lf 7986815033) (lf 1080987066810892384))) (node (node (node (lf 1122313) (lf 7084369471799921393704) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 7674584203072756809742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510321749) (lf 3359055)) (node (node (lf 14429642899) (lf 7084360467899201519662) (lf 14429642899) (lf 14429642899)) (node (lf 141300197744825) (lf 6789149506826970382372) (lf 141300197744825) (lf 141300197744825)) (lf 7449927751) (lf 918841536568459288)) (node (node (lf 6715398561535624495238) (lf 8855301946572114755638) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668971721) (lf 972891882009526342) (lf 128107668971721) (lf 128107668971721)) (lf 131407344877742) (lf 1080971125167358006)) (node (node (lf 855780147877691534) (lf 891820483057057819) (lf 855780147877691534) (lf 855780147877691534)) (lf 1080987069898653896) (lf 210014103650366) (lf 7895981166252251250712))) (node (node (node (lf 11476787339) (lf 8855392010868080934952) (lf 11476787339) (lf 11476787339)) (node (lf 3825639465) (lf 972885281718435862) (lf 3825639465) (lf 3825639465)) (lf 1585320401457348640) (lf 3318163)) (node (node (lf 119309428007063) (lf 7822284274044454305838) (lf 119309428007063) (lf 119309428007063)) (node (lf 97926681079912863791333380) (lf 1153035864822644772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584161833) (lf 783720904101576748)) (node (node (lf 2751766537) (lf 900825483825446976) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 9076861048134287851600) (lf 1679437) (lf 1679437)) (lf 132507057856721) (lf 1080969471201927232)) (node (node (lf 532521) (lf 828737101985218568) (lf 532521) (lf 532521)) (lf 1098997070630109380) (lf 3227913) (lf 810731501045317656)))) (node (node (node (node (lf 1597575) (lf 8265060162915189489688) (lf 1597575) (lf 1597575)) (node (lf 134702591025331) (lf 8560117987306438590472) (lf 134702591025331) (lf 134702591025331)) (lf 135804116066455) (lf 3391789)) (node (node (lf 1225023081257484296) (lf 8264952087519248678956) (lf 1225023081257484296) (lf 1225023081257484296)) (node (lf 499739) (lf 936856480001851424) (lf 499739) (lf 499739)) (lf 1892547) (lf 3342703)) (node (node (lf 1368227) (lf 8855446057362144362542) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 1153029269094957112) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941613) (lf 1008913530592428078)) (node (node (lf 8560118005452542083208) (lf 7822338331533634011208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 100949364644900102929465358) (lf 974935) (lf 123158389325902))) (node (node (node (lf 4764917767) (lf 8855211866882985787432) (lf 4764917767) (lf 4764917767)) (node (lf 101717107957911) (lf 9076734907762302648328) (lf 101717107957911) (lf 101717107957911)) (lf 1008925627905638552) (lf 3293509)) (node (node (lf 47830433718279) (lf 918828887218683948) (lf 47830433718279) (lf 47830433718279)) (node (lf 532543) (lf 129756868476960) (lf 532543) (lf 532543)) (lf 16443580645) (lf 3506559)) (node (node (lf 1368103) (lf 954862082686828596) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 1153030369411907652) (lf 119311039013063) (lf 119311039013063)) (lf 1957999) (lf 1008913530995081268)) (node (node (lf 15906218149) (lf 1080981565829988430) (lf 15906218149) (lf 15906218149)) (lf 6510223433) (lf 206716105818168) (lf 6715371531134182948888))) (node (node (node (lf 110511187370119) (lf 864783492666884136) (lf 110511187370119) (lf 110511187370119)) (node (lf 9076653868811560468630) (lf 8781587005880947834894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510338135) (lf 3391829)) (node (node (lf 7896026202252887867526) (lf 7896017207143898185774) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17181450424) (lf 7674674287159932289060) (lf 17181450424) (lf 17181450424)) (lf 16040927463) (lf 963853888912908312)) (node (node (lf 1384489) (lf 918834384776822838) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 1044953874094161990) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856913489) (lf 105564055650368)) (node (node (lf 1071961176664227982) (lf 118760543928347) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16309215443) (lf 17248821441) (lf 6715398552731947221016))) (node (node (node (lf 1679533) (lf 6641611587432091074604) (lf 1679533) (lf 1679533)) (node (lf 3825541145) (lf 8781587010278994346006) (lf 3825541145) (lf 3825541145)) (lf 141302345490641) (lf 3473761)) (node (node (lf 119309428007049) (lf 900815588220796974) (lf 119309428007049) (lf 119309428007049)) (node (lf 125907840344261) (lf 9076861023945032040484) (lf 125907840344261) (lf 125907840344261)) (lf 128108608430249) (lf 864785697394393132)) (node (node (lf 57727112224777) (lf 918839882334961728) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249052440094493458500) (lf 1062977069904658536) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16577896691) (lf 954873077803057219)) (node (node (lf 1466419) (lf 118756382867464) (lf 1466419) (lf 1466419)) (lf 52232641372183) (lf 3457297) (lf 819738700300075032)))) (node (node (node (node (lf 1597587) (lf 1008889885857792024) (lf 1597587) (lf 1597587)) (node (lf 134702591025317) (lf 7305793433487435923464) (lf 134702591025317) (lf 134702591025317)) (lf 9076798002144061472918) (lf 3424567)) (node (node (lf 1728659) (lf 7896026213243641315372) (lf 1728659) (lf 1728659)) (node (lf 417819) (lf 1107993268392067104) (lf 417819) (lf 417819)) (lf 8929278100447367282850) (lf 3408249)) (node (node (lf 29140078370853) (lf 8855256909476329340980) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 972891881070002232) (lf 40136939708425) (lf 40136939708425)) (lf 16175177963) (lf 864790095440904244)) (node (node (lf 11611234443) (lf 954875276826361932) (lf 11611234443) (lf 11611234443)) (lf 5436465229) (lf 135805995245751) (lf 1008922871206674499))) (node (node (node (lf 11208302727) (lf 7822203205952626606120) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669463) (lf 140751984984072) (lf 135802102669463) (lf 135802102669463)) (lf 778333) (lf 3260743)) (node (node (lf 10268893331) (lf 963864884029276204) (lf 10268893331) (lf 10268893331)) (node (lf 12953575599) (lf 1071984262045827104) (lf 12953575599) (lf 12953575599)) (lf 15906676933) (lf 810731500307120152)) (node (node (lf 100617059377319) (lf 8265105214304626065460) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 1153035866970128452) (lf 119310502125705) (lf 119310502125705)) (lf 110620845065368920025317422) (lf 878307492667850806)) (node (node (lf 7449468967) (lf 882780298318929928) (lf 7449468967) (lf 7449468967)) (lf 132505178579145) (lf 17181868268) (lf 8855193843688383250456))) (node (node (node (lf 109961364447366) (lf 8855301938875533361192) (lf 109961364447366) (lf 109961364447366)) (node (lf 3825655861) (lf 9076861011850404134926) (lf 3825655861) (lf 3825655861)) (lf 778327) (lf 3424599)) (node (node (lf 31337759301641) (lf 7379517380278345973806) (lf 31337759301641) (lf 31337759301641)) (node (lf 680003) (lf 7674737337554715590692) (lf 680003) (lf 680003)) (lf 16577847527) (lf 1008913529116033048)) (node (node (lf 57727112241189) (lf 954863182198456374) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 9076861042636729712710) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7584161873) (lf 954868679756505152)) (node (node (lf 385065) (lf 7674485120582419595272) (lf 385065) (lf 385065)) (lf 1531274456545771588) (lf 3195139) (lf 783709903281045528))) (node (node (node (lf 11745222795) (lf 783720898397323308) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719529) (lf 936838887815544864) (lf 106115288719529) (lf 106115288719529)) (lf 140752589668560) (lf 3162467)) (node (node (lf 14899396750) (lf 7822338317239982850094) (lf 14899396750) (lf 14899396750)) (node (lf 1026937276696404162) (lf 972886382303821862) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1080992019110461608) (lf 94563235029036)) (node (node (lf 92919941079177) (lf 8855355995265201438784) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906480331) (lf 1071986468182671468) (lf 15906480331) (lf 15906480331)) (lf 16577880243) (lf 112155421147203)) (node (node (lf 16308936883) (lf 6125057697579801018376) (lf 16308936883) (lf 16308936883)) (lf 12618104422856248672278) (lf 3522841) (lf 7379562404179991855128)))) (node (node (node (node (lf 4630814725) (lf 8855401009271242670104) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 8781532959386884407304) (lf 1499191) (lf 1499191)) (lf 123709622509769) (lf 3408193)) (node (node (lf 1482899) (lf 7527136367765052981292) (lf 1482899) (lf 1482899)) (node (lf 1466539) (lf 1107994367903711264) (lf 1466539) (lf 1466539)) (lf 7047258181) (lf 3187075)) (node (node (lf 88255274414894044026257412) (lf 7822284277342989189172) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 1044953873154637880) (lf 57729796874309) (lf 57729796874309)) (lf 16175177957) (lf 918833285130903604)) (node (node (lf 8633859947400709554314) (lf 7896161338824648720460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 62128917192783) (lf 135805928128694) (lf 1008923970718318659))) (node (node (node (lf 13355835527) (lf 7084360464600666636328) (lf 13355835527) (lf 13355835527)) (node (lf 105015642742935) (lf 891790796242812942) (lf 105015642742935) (lf 105015642742935)) (lf 12765570287955020955674) (lf 3375437)) (node (node (lf 14429659287) (lf 8265096202707324796972) (lf 14429659287) (lf 14429659287)) (node (lf 1564847) (lf 1108016358136594464) (lf 1564847) (lf 1564847)) (lf 15369543845) (lf 864774695835664408)) (node (node (lf 127005875314855) (lf 864791189248278582) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455598217) (lf 1108004268743245892) (lf 114912455598217) (lf 114912455598217)) (lf 1080995317913796782) (lf 963877534855512118)) (node (node (lf 131403384971431) (lf 108856349032475) (lf 131403384971431) (lf 131403384971431)) (lf 123159329734856) (lf 1999084) (lf 7084324427007554584600))) (node (node (node (lf 9814001136677396004875) (lf 8855355982071061905448) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 3825655833) (lf 1107967979624333334) (lf 3825655833) (lf 3825655833)) (lf 1827031) (lf 3359067)) (node (node (lf 12416393367) (lf 8855256906177794457646) (lf 12416393367) (lf 12416393367)) (node (lf 1728707) (lf 8707800041680603316260) (lf 1728707) (lf 1728707)) (lf 16577781927) (lf 878300894658461736)) (node (node (lf 31338833174537) (lf 8265105215404137693238) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214667) (lf 1071975472529522768) (lf 5302214667) (lf 5302214667)) (lf 141303419363561) (lf 1008911880586788928)) (node (node (lf 368681) (lf 7231799291609604079624) (lf 368681) (lf 368681)) (lf 134704738771141) (lf 3482023) (lf 8855220865286147522584))) (node (node (node (lf 122889) (lf 8855220876281263800364) (lf 122889) (lf 122889)) (node (lf 106115288604825) (lf 828753594659684384) (lf 106115288604825) (lf 106115288604825)) (lf 876647) (lf 3342697)) (node (node (lf 4362346521) (lf 963865983540903982) (lf 4362346521) (lf 4362346521)) (node (lf 98531217785703672605851654) (lf 1108004266729979942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1080992018976014504) (lf 1080971124496269356)) (node (node (lf 128104447402121) (lf 1080969471202017344) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480325) (lf 1108016364713328750) (lf 15906480325) (lf 15906480325)) (lf 7852433461) (lf 963882476215304259)) (node (node (lf 8929043885775664726162) (lf 8560027915313891016712) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 122610110881991) (lf 3227941) (lf 7896071238244798824472))))) (node (node (node (node (node (lf 1138823) (lf 8855337958876459368472) (lf 1138823) (lf 1138823)) (node (lf 11363716799950966136868) (lf 7305739390291907379208) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 135804116164807) (lf 3227943)) (node (node (lf 5436088329) (lf 810742496161595436) (lf 5436088329) (lf 5436088329)) (node (lf 864792845495894168) (lf 1107986671322202144) (lf 864792845495894168) (lf 864792845495894168)) (lf 1876163) (lf 3211631)) (node (node (lf 303139) (lf 8855392014166615818286) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 7674728341350577111096) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906726059) (lf 954858784151855150)) (node (node (lf 828755251310133384) (lf 8855401031261475225664) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197523471) (lf 1153056760375722092) (lf 61028197523471) (lf 61028197523471)) (lf 16443416757) (lf 117653516173379))) (node (node (node (lf 2617368583) (lf 7822194198753371848744) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855654) (lf 972891877848776712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123709622395033) (lf 3178821)) (node (node (lf 1745077) (lf 8855301941074556616748) (lf 1745077) (lf 1745077)) (node (lf 1564735) (lf 1107999865461932064) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 3408255)) (node (node (lf 1026915284316102818) (lf 7896125296833490157620) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114912455614661) (lf 7674737355146901635140) (lf 114912455614661) (lf 114912455614661)) (lf 15906676909) (lf 963869282075697204)) (node (node (lf 11068532865973856059428) (lf 1008922871206674510) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 6510223437) (lf 7852597305) (lf 1080987063388209219))) (node (node (node (lf 2751668233) (lf 7379517376979811090472) (lf 2751668233) (lf 2751668233)) (node (lf 9076653869361651925142) (lf 9076626824669780443150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510321741) (lf 3457359)) (node (node (lf 12282159239) (lf 7527082325669036064814) (lf 12282159239) (lf 12282159239)) (node (lf 12953567416) (lf 7674593222366639472676) (lf 12953567416) (lf 12953567416)) (lf 7449927719) (lf 83568118751256)) (node (node (lf 8486285992611741450374) (lf 7896107283534492270646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311039013001) (lf 8560226107782356140102) (lf 119311039013001) (lf 119311039013001)) (lf 1974385) (lf 900825483422752832)) (node (node (lf 1071961176664260774) (lf 936856480001851419) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1728595) (lf 1720439936224313406) (lf 8264916047727113371672))) (node (node (node (lf 13624270987) (lf 8265105207707556298792) (lf 13624270987) (lf 13624270987)) (node (lf 3825639449) (lf 7674737329858134196246) (lf 3825639449) (lf 3825639449)) (lf 12986944728738600452128) (lf 3375457)) (node (node (lf 12416393353) (lf 7896071250339426730030) (lf 12416393353) (lf 12416393353)) (node (lf 97926681115941660810297348) (lf 1044953871812460580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 108807456308923179341512744) (lf 878297596391964716)) (node (node (lf 7046766629) (lf 7896107289032050409536) (lf 7046766629) (lf 7046766629)) (node (lf 59928551710789) (lf 9076870055333542608976) (lf 59928551710789) (lf 59928551710789)) (lf 141303419347153) (lf 1080971125838446656)) (node (node (lf 925737) (lf 882780298318970888) (lf 925737) (lf 925737)) (lf 1761367) (lf 3293449) (lf 8264952076524132401176)))) (node (node (node (node (lf 1204363) (lf 8855355973274968883224) (lf 1204363) (lf 1204363)) (node (lf 12148170917) (lf 8781478916191355863048) (lf 12148170917) (lf 12148170917)) (lf 8191327264458147414166) (lf 3211569)) (node (node (lf 1204243) (lf 8855247897879028072492) (lf 1204243) (lf 1204243)) (node (lf 516147) (lf 118760409694240) (lf 516147) (lf 516147)) (lf 1990891) (lf 3482023)) (node (node (lf 1400995) (lf 7084369478396991160372) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 7674737348549831868472) (lf 1646665) (lf 1646665)) (lf 13429734148749317144652) (lf 1080959579020197934)) (node (node (lf 1044936279962468488) (lf 1008916274136858696) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 100949364644899552838074382) (lf 974903) (lf 131948912164931))) (node (node (node (lf 4765048839) (lf 6715398561528040243240) (lf 4765048839) (lf 4765048839)) (node (lf 105015777091751) (lf 1153035862943596552) (lf 105015777091751) (lf 105015777091751)) (lf 977398781112287384) (lf 3342661)) (node (node (lf 47832447000599) (lf 7822338316140471222316) (lf 47832447000599) (lf 47832447000599)) (node (lf 516151) (lf 130856380121120) (lf 516151) (lf 516151)) (lf 15638241477) (lf 3539327)) (node (node (lf 88858040197222780681601030) (lf 1008905279020580916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035271) (lf 972891881875308612) (lf 128107132035271) (lf 128107132035271)) (lf 7584211023) (lf 1080962874132160564)) (node (node (lf 129753983303844) (lf 1080987063388209230) (lf 129753983303844) (lf 129753983303844)) (lf 7583965257) (lf 206716105719864) (lf 7084306412609045069848))) (node (node (node (lf 110512261111943) (lf 7822284270745919422504) (lf 110512261111943) (lf 110512261111943)) (node (lf 1515577) (lf 9076734911060837531662) (lf 1515577) (lf 1515577)) (lf 6510338127) (lf 3424597)) (node (node (lf 1253401) (lf 8264952088618760306734) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 8560118002699601379364) (lf 565315) (lf 565315)) (lf 16577798375) (lf 963877532842246168)) (node (node (lf 2751782949) (lf 7896125297933001785398) (lf 2751782949) (lf 2751782949)) (node (lf 8560226109437932765320) (lf 1062968272603676742) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7584211049) (lf 105558351306816)) (node (node (lf 8781505959233624260750) (lf 1071971067906097179) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14430134419) (lf 141303419248833) (lf 7084333434206809341976))) (node (node (node (lf 13691617418) (lf 6715398563727063498796) (lf 13691617418) (lf 13691617418)) (node (lf 106115288719541) (lf 1071975468637208598) (lf 106115288719541) (lf 106115288719541)) (lf 141302345441489) (lf 3490145)) (node (node (lf 972878684850667656) (lf 8265042160611307880494) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8412670172896167502018) (lf 9076870031144286797860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132506789388457) (lf 864785690951942188)) (node (node (lf 7046897705) (lf 7822338327135587500096) (lf 7046897705) (lf 7046897705)) (node (lf 12249124504285802504266) (lf 1071984269159415912) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16443662547) (lf 963880277192015939)) (node (node (lf 3691421747) (lf 1044909887320227848) (lf 3691421747) (lf 3691421747)) (lf 65426780905495) (lf 3522833) (lf 7896026202248525037592)))) (node (node (node (node (lf 873787397950750854) (lf 1080947480969461784) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 16443187381) (lf 7674728314962298044424) (lf 16443187381) (lf 16443187381)) (lf 9076798001593970114710) (lf 3473723)) (node (node (lf 12013723795) (lf 8264961094718503436332) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455200006170) (lf 140750642249760) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1876069) (lf 3424633)) (node (node (lf 88255274414894044227608610) (lf 7379562419573154644020) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874311) (lf 8560226100085774745656) (lf 57729796874311) (lf 57729796874311)) (lf 15906726093) (lf 864790088998453300)) (node (node (lf 15772000427) (lf 963882476215320652) (lf 15772000427) (lf 15772000427)) (lf 53331750412361) (lf 135805189939383) (lf 1008922877850550356))) (node (node (node (lf 13355786375) (lf 7895990182247599030312) (lf 13355786375) (lf 13355786375)) (node (lf 100617327796375) (lf 9076861008551869251592) (lf 100617327796375) (lf 100617327796375)) (lf 761939) (lf 3293511)) (node (node (lf 118207768879251) (lf 1008900880974069804) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581247) (lf 1108013059601661984) (lf 1581247) (lf 1581247)) (lf 15906676901) (lf 878300893584719896)) (node (node (lf 96218610196615) (lf 8855446060660679245876) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 1044953873959944260) (lf 128106595147913) (lf 128106595147913)) (lf 132507192090799) (lf 107214598160438)) (node (node (lf 7449468943) (lf 891787497707888648) (lf 7449468943) (lf 7449468943)) (lf 132506252353741) (lf 17181868268) (lf 6420241640352802766872))) (node (node (node (lf 109962438189190) (lf 7822320299542938452008) (lf 109962438189190) (lf 109962438189190)) (node (lf 4362543159) (lf 9076870019049658892302) (lf 4362543159) (lf 4362543159)) (lf 778319) (lf 3473751)) (node (node (lf 1261038684137005078) (lf 7822239238048180518958) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1614019) (lf 972886382169604132) (lf 1614019) (lf 1614019)) (lf 16040911047) (lf 1080947480969371672)) (node (node (lf 3825541159) (lf 1008906378532208694) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 9076870049835984470086) (lf 1663051) (lf 1663051)) (lf 132507192107241) (lf 954870336271843392)) (node (node (lf 532527) (lf 972855593964519432) (lf 532527) (lf 532527)) (lf 1531287651155091538) (lf 3219847) (lf 7822203197156533583896))) (node (node (node (lf 11745222791) (lf 7822203208151649861676) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719513) (lf 118758261948448) (lf 106115288719513) (lf 106115288719513)) (lf 140752589619408) (lf 3178857)) (node (node (lf 14899724438) (lf 8265060175009817395246) (lf 14899724438) (lf 14899724438)) (node (lf 1026937276964839618) (lf 972891879862042662) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 8855486620552901755048) (lf 954857684640227372)) (node (node (lf 128104447402149) (lf 954868679756595264) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323589) (lf 1108015265201700972) (lf 130306155323589) (lf 130306155323589)) (lf 2007157) (lf 112163272900684)) (node (node (lf 12282388627) (lf 6789140484234552836104) (lf 12282388627) (lf 12282388627)) (lf 119311441748167) (lf 3244321) (lf 7527136356769936703512)))) (node (node (node (node (lf 1105927) (lf 8855446045267516456984) (lf 1105927) (lf 1105927)) (node (lf 31339772698647) (lf 7674737322161552801800) (lf 31339772698647) (lf 31339772698647)) (lf 123709622509721) (lf 3440961)) (node (node (lf 1745043) (lf 864785691690139692) (lf 1745043) (lf 1745043)) (node (lf 12752142506) (lf 118761215098912) (lf 12752142506) (lf 12752142506)) (lf 7047258149) (lf 3219847)) (node (node (lf 99517413531813) (lf 7896071253637961613364) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120437257) (lf 1071975470918910008) (lf 44535120437257) (lf 44535120437257)) (lf 132507057823917) (lf 98961281540148)) (node (node (lf 1417261) (lf 8855392030659290234956) (lf 1417261) (lf 1417261)) (lf 6510223439) (lf 1112522164304265398) (lf 1008923977362178134))) (node (node (node (lf 11208417415) (lf 7379508369780556333096) (lf 11208417415) (lf 11208417415)) (node (lf 135802505322663) (lf 936826793187606542) (lf 135802505322663) (lf 135802505322663)) (lf 1827027) (lf 3391821)) (node (node (lf 100615582834823) (lf 8265105209906579554348) (lf 100615582834823) (lf 100615582834823)) (node (lf 1581121) (lf 140753461166112) (lf 1581121) (lf 1581121)) (lf 7449944167) (lf 878307490654584856)) (node (node (lf 100617059360903) (lf 7822284278442500816950) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 140751985475652) (lf 128107668906181) (lf 128107668906181)) (lf 1080995317913796782) (lf 1008906378532118582)) (node (node (lf 131403384971407) (lf 114354578259995) (lf 131403384971407) (lf 131403384971407)) (lf 131955422757064) (lf 210014640652382) (lf 7379472332187444281368))) (node (node (node (lf 1171595) (lf 1008898681950814248) (lf 1171595) (lf 1171595)) (node (lf 35737953542169) (lf 7674584207470803320854) (lf 35737953542169) (lf 35737953542169)) (lf 1843297) (lf 3391835)) (node (node (lf 14563877015) (lf 7379562416274619760686) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 8781587017975575740452) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 878301994170105896)) (node (node (lf 57728185999399) (lf 8855401025763917086774) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 1108004269548552272) (lf 15772262603) (lf 15772262603)) (lf 132507192074449) (lf 1008911876090257472)) (node (node (lf 532525) (lf 7305586267904576503816) (lf 532525) (lf 532525)) (lf 14564368581) (lf 3547567) (lf 6715425574329711493144))) (node (node (node (lf 270351) (lf 6715425585324827770924) (lf 270351) (lf 270351)) (node (lf 7084382990303170461848) (lf 118758396182560) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 106994141370981130044981282) (lf 3195245)) (node (node (lf 6509830169) (lf 1008901980485697582) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 140751985229862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1925227) (lf 878300895061114926)) (node (node (lf 101716168319113) (lf 7896161332227578953792) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062963875027697860) (lf 140753462034542) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16443662549) (lf 1008918473160097859)) (node (node (lf 1482805) (lf 6789149491433807593480) (lf 1482805) (lf 1482805)) (lf 122610110881943) (lf 3309861) (lf 8265006119719660945432))))) (node (node (node (node (node (lf 1204359) (lf 918817892102406168) (lf 1204359) (lf 1204359)) (node (lf 101716973740197) (lf 7674674271766769500168) (lf 101716973740197) (lf 101716973740197)) (lf 135804116164759) (lf 3309863)) (node (node (lf 663561) (lf 7822230229749414133804) (lf 663561) (lf 663561)) (node (lf 864792845361676440) (lf 140749836845088) (lf 864792845361676440) (lf 864792845361676440)) (lf 1925351) (lf 3244399)) (node (node (lf 319523) (lf 8265105211006091182126) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 972885284000137272) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040943787) (lf 963877534318641198)) (node (node (lf 1044936279962468516) (lf 8855446067257749012544) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 100949364644900102929465414) (lf 1103514964915290292) (lf 117660831105102))) (node (node (node (lf 4764852231) (lf 7895981175048344272936) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407855638) (lf 8560226073697495678984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1008925627905638600) (lf 3195205)) (node (node (lf 116560313385106) (lf 8265042159511796252716) (lf 116560313385106) (lf 116560313385106)) (node (lf 4362592311) (lf 140751447654432) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 3441023)) (node (node (lf 1026919682362613922) (lf 8265060178308352278580) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 119310502125765) (lf 972886384317087812) (lf 119310502125765) (lf 119310502125765)) (lf 15906480301) (lf 963877534721294388)) (node (node (lf 11611234469) (lf 1080980466318344270) (lf 11611234469) (lf 11611234469)) (lf 7583965261) (lf 206716105818216) (lf 1080987068958376032))) (node (node (node (lf 4899151881) (lf 819747496393097256) (lf 4899151881) (lf 4899151881)) (node (lf 9076626847213796245654) (lf 972885281181564942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241820749) (lf 3490127)) (node (node (lf 14429642887) (lf 810743595673223214) (lf 14429642887) (lf 14429642887)) (node (lf 140750441922744) (lf 972868789983297572) (lf 140750441922744) (lf 140750441922744)) (lf 7986798663) (lf 107212584894488)) (node (node (lf 8486322021408760414342) (lf 8265042165009354391606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906121) (lf 8781587036667273412678) (lf 128107668906121) (lf 128107668906121)) (lf 62129856946281) (lf 918839882200670272)) (node (node (lf 1071952929991475342) (lf 118760409694235) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 5839167571) (lf 17248952545) (lf 8855211858086892765208))) (node (node (node (lf 1417355) (lf 8855401018067335692328) (lf 1417355) (lf 1417355)) (node (lf 4362543145) (lf 972886381230080022) (lf 4362543145) (lf 4362543145)) (lf 1585320401457250336) (lf 3408225)) (node (node (lf 14563877001) (lf 8265006131814288850990) (lf 14563877001) (lf 14563877001)) (node (lf 97926681115943859833552900) (lf 1108004266595762212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132506789404873) (lf 878300894926897196)) (node (node (lf 31338833158153) (lf 8265042170506912530496) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 1153052360450097232) (lf 59928820162629) (lf 59928820162629)) (lf 141303419314385) (lf 918844280247222339)) (node (node (lf 925761) (lf 891787497707929608) (lf 925761) (lf 925761)) (lf 65426781003847) (lf 3326217) (lf 8855247886883911794712)))) (node (node (node (node (lf 1335435) (lf 954846689524039704) (lf 1335435) (lf 1335435)) (node (lf 16443154611) (lf 9076626821371245559816) (lf 16443154611) (lf 16443154611)) (lf 9076798002144061571222) (lf 3326257)) (node (node (lf 1237139) (lf 7379517379178834346028) (lf 1237139) (lf 1237139)) (node (lf 516139) (lf 1044942872669356064) (lf 516139) (lf 516139)) (lf 1925315) (lf 3252619)) (node (node (lf 1466531) (lf 7527091336166825705524) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 972886383511781432) (lf 44535120453701) (lf 44535120453701)) (lf 13429734148749317144620) (lf 1080959575597277230)) (node (node (lf 1044936279962452104) (lf 1080973869248528456) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1712209) (lf 7986667575) (lf 131954482479182))) (node (node (node (lf 9597689991) (lf 7084333443002902364200) (lf 9597689991) (lf 9597689991)) (node (lf 101717107859607) (lf 1044953869933412360) (lf 101717107859607) (lf 101717107859607)) (lf 1008925627905540248) (lf 3162439)) (node (node (lf 47832446984211) (lf 8855355984270085161004) (lf 47832446984211) (lf 47832446984211)) (node (lf 516143) (lf 135254426697760) (lf 516143) (lf 516143)) (lf 15638241445) (lf 878296495538143256)) (node (node (lf 88859811084653856798556166) (lf 1080962874132250676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 8560226106682844512324) (lf 114912455614601) (lf 114912455614601)) (lf 7584210991) (lf 864791194952532022)) (node (node (lf 1433647) (lf 8855446078252865290324) (lf 1433647) (lf 1433647)) (lf 7584096337) (lf 206715971502136) (lf 7822176175558769311768))) (node (node (node (lf 110512261243017) (lf 7896071247040891846696) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737953558581) (lf 1044953870336065550) (lf 35737953558581) (lf 35737953558581)) (lf 794719) (lf 3359063)) (node (node (lf 18143619768329) (lf 8855247898978539700270) (lf 18143619768329) (lf 18143619768329)) (node (lf 581699) (lf 7674728330355460833316) (lf 581699) (lf 581699)) (lf 15638257863) (lf 1008895936929988632)) (node (node (lf 31338833174565) (lf 8265060179407863906358) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 1071975471858434118) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7584211025) (lf 107215269249088)) (node (node (lf 4362461229) (lf 639585916024897544) (lf 4362461229) (lf 4362461229)) (lf 1744981) (lf 141303352131776) (lf 7379481339386699038744))) (node (node (node (lf 1171471) (lf 7084333445201925619756) (lf 1171471) (lf 1171471)) (node (lf 101717107974313) (lf 1108004265656238102) (lf 101717107974313) (lf 101717107974313)) (lf 123709958062288) (lf 3514795)) (node (node (lf 12819030159) (lf 8855337970971087274030) (lf 12819030159) (lf 12819030159)) (node (lf 954875284611965122) (lf 8560118003799113007142) (lf 954875284611965122) (lf 954875284611965122)) (lf 132506789159081) (lf 900814488306475052)) (node (node (lf 7046766601) (lf 7896125303430559924288) (lf 7046766601) (lf 7046766601)) (node (lf 14027432139) (lf 1108013066178445416) (lf 14027432139) (lf 14027432139)) (lf 16443662515) (lf 1080973869248479299)) (node (node (lf 12282405043) (lf 1071931485487104008) (lf 12282405043) (lf 12282405043)) (lf 12618104422856248672326) (lf 3277079) (lf 8264961083723387158552)))) (node (node (node (node (lf 2483101701) (lf 8855392002071987912728) (lf 2483101701) (lf 2483101701)) (node (lf 16443154597) (lf 972885280778911752) (lf 16443154597) (lf 16443154597)) (lf 123709622509781) (lf 3350935)) (node (node (lf 1253523) (lf 8855256905078282829868) (lf 1253523) (lf 1253523)) (node (lf 1564851) (lf 936857579513495584) (lf 1564851) (lf 1564851)) (lf 7315726437) (lf 3449251)) (node (node (lf 88255274378863047984037892) (lf 7527136372163099492404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 9076734934150581715000) (lf 44535120453641) (lf 44535120453641)) (lf 15906726061) (lf 878307492533633076)) (node (node (lf 11745452171) (lf 1008918473160114252) (lf 11745452171) (lf 11745452171)) (lf 62127843434569) (lf 135805928259798) (lf 1080980466318344259))) (node (node (node (lf 10134610055) (lf 8264925063722461151272) (lf 10134610055) (lf 10134610055)) (node (lf 135801968418983) (lf 9076870015751124008968) (lf 135801968418983) (lf 135801968418983)) (lf 761931) (lf 3342663)) (node (node (lf 10268893319) (lf 1080958476085739564) (lf 10268893319) (lf 10268893319)) (node (lf 12819292335) (lf 1071986461069115424) (lf 12819292335) (lf 12819292335)) (lf 16443547845) (lf 878301993096364056)) (node (node (lf 127005338443943) (lf 7379562420672666271798) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311039013061) (lf 1062968272469459012) (lf 119311039013061) (lf 119311039013061)) (lf 132507192058031) (lf 954863182198366262)) (node (node (lf 61026049777679) (lf 118756382826504) (lf 61026049777679) (lf 61026049777679)) (lf 132506252353737) (lf 2097396) (lf 6641602569237720039448))) (node (node (node (lf 900812294652502150) (lf 8265042157312772997160) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31339772715033) (lf 936831191234117654) (lf 31339772715033) (lf 31339772715033)) (lf 15101321431) (lf 3490135)) (node (node (lf 1261038684137005064) (lf 7896026214343152943150) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1630403) (lf 972891879727824932) (lf 1630403) (lf 1630403)) (lf 16040911015) (lf 1080971123154092056)) (node (node (lf 2751782921) (lf 1080963973643878454) (lf 2751782921) (lf 2751782921)) (node (lf 5302231115) (lf 1044953874765250640) (lf 5302231115) (lf 5302231115)) (lf 141303419363565) (lf 963875879145463872)) (node (node (lf 7583834159) (lf 9076437670186895654920) (lf 7583834159) (lf 7583834159)) (lf 1531287650685304900) (lf 3350935) (lf 7895990173451506008088))) (node (node (node (lf 95667109314694) (lf 7895990184446622285868) (lf 95667109314694) (lf 95667109314694)) (node (lf 106115288703145) (lf 1071946878649925664) (lf 106115288703145) (lf 106115288703145)) (lf 843877) (lf 3211625)) (node (node (lf 14899724430) (lf 8855355985369596788782) (lf 14899724430) (lf 14899724430)) (node (lf 1630279) (lf 1153035864956862502) (lf 1630279) (lf 1630279)) (lf 1049465172316979368) (lf 1008913530458210348)) (node (node (lf 101716168335497) (lf 963875879145553984) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432133) (lf 140753327816812) (lf 14027432133) (lf 14027432133)) (lf 7852679221) (lf 954875276826345539)) (node (node (lf 16308953267) (lf 7674584199774221926408) (lf 16308953267) (lf 16308953267)) (lf 135804250415315) (lf 3178789) (lf 864774696573861912)))) (node (node (node (node (lf 1543577607) (lf 6420241649148895789096) (lf 1543577607) (lf 1543577607)) (node (lf 30239992635415) (lf 972886380290555912) (lf 30239992635415) (lf 30239992635415)) (lf 119311441666201) (lf 3506497)) (node (node (lf 1482905) (lf 7822284272944942678060) (lf 1482905) (lf 1482905)) (node (lf 4362575925) (lf 1044949469739221024) (lf 4362575925) (lf 4362575925)) (lf 7315693637) (lf 3416479)) (node (node (lf 125905692598437) (lf 8265006135112823734324) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 1108004267937939512) (lf 57729259970569) (lf 57729259970569)) (lf 16175177933) (lf 107214463942708)) (node (node (lf 3020251173) (lf 8265105227498765598796) (lf 3020251173) (lf 3020251173)) (lf 7583965263) (lf 135805122822326) (lf 1080981565829988419))) (node (node (node (lf 13355901063) (lf 8264952085320225423400) (lf 13355901063) (lf 13355901063)) (node (lf 135801968320663) (lf 118756785520654) (lf 135801968320663) (lf 135801968320663)) (lf 1827019) (lf 3440973)) (node (node (lf 118207768879239) (lf 8855401020266358947884) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543137) (lf 1108019656671526944) (lf 4362543137) (lf 4362543137)) (lf 7047274567) (lf 900803493190197272)) (node (node (lf 127005875364007) (lf 7896071254737473241142) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 9076861041537218084932) (lf 119310502109321) (lf 119310502109321)) (lf 131957436268718) (lf 1008913531129298998)) (node (node (lf 131404458746023) (lf 14495776795) (lf 131404458746023) (lf 131404458746023)) (lf 131956429430988) (lf 210014640652350) (lf 774702704026288152))) (node (node (node (lf 1400971) (lf 1080956277062484008) (lf 1400971) (lf 1400971)) (node (lf 4362543157) (lf 7305793441184017317910) (lf 4362543157) (lf 4362543157)) (lf 1585320401457348688) (lf 3440987)) (node (node (lf 101715094462601) (lf 7527136368864564609070) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734412161093) (lf 9002947946860493013028) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 1008898681950724136)) (node (node (lf 57727112241161) (lf 8855446061760190873654) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 140751985573968) (lf 13758980235) (lf 13758980235)) (lf 141303419363537) (lf 1008913531800387648)) (node (node (lf 7583834157) (lf 7674521149379438624776) (lf 7583834157) (lf 7583834157)) (lf 16443449557) (lf 3178761) (lf 7084360455804573614104))) (node (node (node (lf 5436088335) (lf 7084360466799689891884) (lf 5436088335) (lf 5436088335)) (node (lf 864792845495992488) (lf 1107976775717404704) (lf 864792845495992488) (lf 864792845495992488)) (lf 1892581) (lf 3244397)) (node (node (lf 53330676293657) (lf 1080959575597367342) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023060679) (lf 9076861025044543668262) (lf 127008023060679) (lf 127008023060679)) (lf 7449976939) (lf 864786790262095907)) (node (node (lf 128105521160357) (lf 8265096213702441074752) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028331806791) (lf 9076861061328427384936) (lf 61028331806791) (lf 61028331806791)) (lf 16443662517) (lf 1080976068271767619)) (node (node (lf 64325255864357) (lf 972868788104249352) (lf 64325255864357) (lf 64325255864357)) (lf 135804250415303) (lf 3326245) (lf 8855301930079440338968))))))
set_option maxRecDepth 524288 in
private def p20332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15442a68bcb15b530c653985a50b462b7c570856b09b6165a402c55109c9189e313804888130f7c40285c7086103960728056880b10242024331807e0cc2183c4cf05ae00d4183469d81d630c233ec69d0cf91a1e3478686987f039c02b468b8a66182430b868a867b12b41ee833c95b30c3402a4a7395b227dc0178a4300fa29ca5ffcc4f17fe2b3a5cbc10702ae30fa4fbcb9713ed319615d80f098c7130c1c282fa98c30ad40784c5f843a310a62ec0e700a52b665cb89f715b23174029834715ad31760738ad698b70f7c218447988b60ad407b42f385aa0bca23bc47908ee316610e813098a70b546294c4f87ba0f7c6278ace98af082414e4c3389fe1442198c4cf05ae0cc46194c5584560a72263c1af00ed088e1678223098e310c29dc53b0c69314e1bd82f098a30dc42204405880a1102627c4a315bd08f62b7829c846f08dc11e829c97972f2c56e4c4d8216051a625c3e1042a161a118c231028d3126166801905c92f6e06d8bda988f1554265853c867b0b5419e4c0783320a72313cc070c4d31162b585969887041c26481309883100c2cd433d867a0bca61fc1b1025d30f631a853b025d30ee075805898730f7c10a80a68a77198c30343fd820e04c4319812f04362b840d784d31772123429d43f987fa0fe42204c3797f619d25cbc08314e510f60d9812e88270b5c19482f28823104421e84128bdf01045cb440f8792103a058c2cd00560c441f684c70bde02c261ac4b707b62ffa5ccc2d5173118ce11186888bdf17bc31944c7898e0fb417e45e58cc61792124c0e10062015a123c247052e0922344c1070d1130ce20083088d131304014813086070b5c18145ef8d1217ba618c183068e0162617c03b060d30b622b846e824704240914c2988e20d142394c1d876e171c2394c17982e20541c9880c982f0e9c1cf8806982b08fc119818697d3116407b42eb867e0cec60c82ea82930ae415d814897b30adc1204997873e0ebc1d3899696bb023c05342eb867e0cec02682eb0576308c60b42eb97b20cfc1a0833b009a013c175837b18291b3e02e806c85d716e416a82eb0d9e2d7400a8091011e173c14e80f10ad206f403b4b5d80d230a2175cb8d058a09cc1758b5d17d13056036805d182d2fa65f4806d05d22f3c0534be9801a2fa25aecbcf08b6029c174859f80da017407b42eb858a09cc16a810d00be005403682eb06e2023c04984410b3e116c0788077037a15a42cd8b5d183a26c25aec0fd0fe22d7440d459f858a09cc5c68c148b37166c244859e982b027422d85bb0b0e15ac60a80fd03c2307445e4c2b83c21f1260ac1e10f862d743dc4bd9809a2f6415a8c1500d630a660d85ba982b06a416a8c14984f042c26d814897b30cec19f8c1917b1308e02e807697b30134027806b0d9e0b545ec8067002a027417a84b30d9e019c00a808f035a0a640c88c2297b3019c5ec4c2591ce07644c346cf8d9e040407e86b88d9f1d6c07d86ce984701dc0784c15975e3052610c2b50591307e11386a70c271a5c3094b5d8b1e2d7260ec58b16bb02245ae4c1b85aa12dc1f082f497b301ac16a84bb17b2027417a4c178112305a60cc45908dd305e03e8a48982b0a7403380910029304e15982c4801300242494c1189920bee16782fa981f0b3c01682fc981b07bc14e4c0b8216135c2494c0982ee135c0198144980f1a742f04c0589ca04bc601c5410ce91a8635086a30c9130060c881c28c9b1a5c3264bff85aa0cfc1794bfd899613ca34ac5ab0bb3176434a42e3859a0b8a5fdc69b0c5d045e082811697f300c40294bf7859a126c18d82e297eb16142db4bf381ea0aec29f4bf186ae11141b54b9d85722e725f7c5810afa124a2eac58b0b79174e336866f0c3d12c62db85b90ad612c42494003800617542e9436f80c20dbc0364407880e11025f6c4650b862fae5c8866497d3032c02e80f097cf19a42f8c6970be12f9624e811697c70f7c2154be183ee0a725efc1ef04852f765898b570b462d725edc08f01952f6616a810900292f5e1e4844097ab12ec178462b8cc618aa2fcc69d0bf12f4e1968bd1899e2f225e7c091053917fe10b80a68baf175c2ff4bcd85ae0c125e4c2d7060d2e5e16b8bc88c8b2e5c3224bcb8a0214e25e4c4dd060d2f1e085814887630ec423746438c861a8c3324bc5813a0052185c2d706152f0e35186428cff1a3c33f4bc18d3a189a327c6a30c9d176e2ed86448c171a7c30546578cde195a5dfc5d90ca517f631586630bf92ef6313869d0ced25a60ea89688c43172c310456d8ada110227dc191038913e627c847f09f52eee244848d0a712e5622a8b949773134c2cc4bb788aa14b42de4bb584f60b125d8c279058918861da83b1176218825d9c29b03992ec603588a8975f0434087829c975b0b045c585c29153079c0ee88a89757149c2dd4ba98c36184634f8610974f0b6416d8440974b0f1c1ea4ba3878e0fca5d0c1ef173f064414e4b9d817203d25cdc4ab09e12e6625b82f28ce717dc2a0c69b0c0114fe29f84870a8118864b4806b03c222622eec5dd0c41174629684550b1a16f223ec5d10ce611f25cbc68d0d512e5629685c29727023c00a4b918d461a825c7c43707152e3613b82c497171a843518618971311342324b87891a120405085bb013e161a234c35d06f9119e234843308cd) (ReplayFast.packedGroup 6 0x2e0c61a8b3f0636154c33186770bf22e14608801b02320994073840884472dd461b8b7f097a12fc5c0822316a530e62b38b84986f2dd41a38c3715fe13242628b5302622e0261bcb7518630d1c019817b187d09261a38181049130be014821d0d2d1a36200868c98232dd424d8499167e30d45c14c099796302402841c18aa612fc019837f07022e045298bcb038230260b98aea980b12e40934c0385662e325ffc5f90cee13925fbca5300fe2ae2351c4cb0d4517f625381170bfa0b925f8c4d1095e05166268145024e06ec0924be5868201525eac46d17092f2e00d849d09ca19dc5e085f917930b8c08b8ba186c6067436743f780360b9408c83cf07ed19ee260867a973313040af812e94e715045cb8495001a29ca5cbc4c9005a2b8e2a084c7025d191e26b8bc6838307043234adb84ea0b12282c29d0352141456d4ae188c616743334adf8332124a56ec58b10212b6e02f819a95af0d9c5fb4ad383760a12567c22b01952b2e0148bfe958b13541854233804a08ca33dc66d0aa619ea539c21b0195297605682fc93ef06c40974805857203c2330c21d0cc11a8e2ad84f08d3f1334622465b8cb62b340ac8ac28d371164079468f87c22e62346c035179918f601a863c8d130a6c125467b9806198a337c4bf05f519b601281b1098204ba331c49b09c919861b0853b8a76125232ec4b305e1136e07080528467136c26481b10c6e08cc097465b82da0554564464789ae0512320cad5061e2b4231ec4cf03f508c62608230836f130c0db423f85aa08fa31cc0e9187118d60108b9688ef00a423b462f805a317a311c10517c9175622985d485cf0e445f84115820a045208dc105023504660828118825b0b341734107820e04b217ec2cf05f904be083812e8be7188c2f945ed8c4617b230bc66f0cd9185633786468c1f185c30745e78c2e179a304c6630c69016e346805a8c031a3432045f58d1a18e22f5c68d0bd5167634f859c8bd31a7c31e45a18d4616822d1c68f0be910ee330843a8b43196c21d459d8cba10ea14ac6150529016e2f4805a89b71324016838105f512560168c4288070b5c6174149821605221b0c02d1821066e086819a828b042c0a2430985b20d82094c1090251049e0848126824b042409241438216050a177c2d505dd0bd616a82f483f70b5c184410f821e07ea178c2d505e10bb616a82ec860b0b545ea423f86ee0bc2105c29b0532090a046c9f7047e00c4046840300a102361828ad3011a00b456289f7047e05dc1054403860a2b4c046802d158a08fc4fb80df0417082c56540b381660052182c9f7047e00c416b8ad706661004182423f892a27dc56b823f00662974015840315a512564fb8ad7047e00cc046840389ba0ccc5e4423f94ba08fc56243fd806a0c2a11fcad713ee00a4046803506663172118c1591809088e1998131806a02c626a8bc8811b27dc5398ad3011a02c41888ad7159e30d456f85a50b42310456540b195ae02340588131159502c60468ad315ae082c0588ac4841729cc11f8ad6811b27dc04680cd15a629cc111830d0622082c56b422394ba08c45628223092a2b5a111cad314e605641118ae1011a12fc1678c0515ba134c5e586170c12310c05682fd0c6a198c33c83fc846327dc04680cd006608c4565817700a108c65398ad3097e2b5c1188c37092a29cc2d284db15be2b8c2d88ada84632b4c6188231159506fe2598c5283770adc5d0414782ee00cc0858c0909ae06ec0df814687ef07f4053423193ee05dc019808d019a318a046cad715a627dc53980e7011a0c34188820b959e0b5461a83dd05de2b7c21684310b42115c57083f718a1023624a8ad3011a2b140588acb026229741058ae104621a6c33a83fd94e612fc0ac8c0509ca2b742a284d307fa2f2c119c6170c1108c653980b1159604c452e820b15c212fc16786010c5e0bf41f28a7302b21672105ca7302b2088a098c9f701ce29cc018808f18722b7c2d08ae10466100c5ed40b1892a29cc25f82cf0b4a168c0ae8adf15c22b8c2b585b115b602c452e86890c12185c31b867b05fa13941f2854718d62b72058c49513ee039c53984bf0062023c201813118d61a6c56e8675187902364fb80e715a629cc019820b14ba20145658177046230fc570833f0b422b3c56f83df042a0a0c053821b011a02c2402c49514e62b4c25f85a515be2b8c61886350cc619e42d88adb09b705b4402420b94e6082c565823f8b462b8426d8403047d2ffe0ae86888263041c16786010c5e04c417e821b07ca032a0a3c147045308a414e449593ee29cc24a849b17fd31ae2698596979729cc25f867b179530160838c04988331045704c05836615346024a4398061392105ca7313ee05dc019823115c2168456f80eb02162b4c1178143028e0a0c14284d704160acc56e829d0372290c1c2858d0fd5318e02889f698b3019403b4bed889e2fb2329c43b0ca60fca5e5cbcb09c908c60858230989f199c325c69f0c9530f62a384e485cb0b341724697820e04c2344c107098231620dbc10718c606dc61e459d989e1a2211fc23f14e616942ce856b15bd10f6083843c8cbf10ec329c6530d2e197a634c0610881319e24d84bd0a9a1392620c2331881312e2b584b71895313e10d859a8463136c1184c3194e612fc16782fd07ca30c25e5ca730a8a)) (q (ReplayFast.packedGroup 6 0x66e031819a9a0b079c0ee88c0840f06b4103829c9a07078c0f38868990b0e4c6424d01832a0d7267fc5dd058133f615c829c99f7065c0824121824233e60c881ac99ab14d429b84928b530ab42d44c6f8982335226dc4bf09b519ee18d867a82930abc63740418082052266bc02319ad33161c88cc48bfb006c2fe4acf812a2b3a4fbc02513ed0a561568294894b006c2524b83805a2e0a336c1590cd9338615a8be889bb0e142a484c3036a13fc29944b5896a1372107c20f19c133de15a8cae99eb01745e24bd982662f6214ac453052933ce227846299e304dc29b84fa99df03fc23342c98b920b22676c4590b9a11ca675c46319d32fac2e04105856e0412673c43508660aac2c58c770b81304608e81ac972707140e4805d182108665c9821899cb149c2dc4ce387ce167226ec1ab0251052626e830b08b6052407a4cb388a20f1c65983f099c302445ba4b9980422e621fbcbc10bf20fda66fc341060d337600d84a705c9336e018808f01b2032a521ca43025d03ae029805501d6061a66cc01b094e045a004c00b001118d624d82e28a7b132431a45018a0213542ac853c824b12d40d5812499af0c4c17d4cd5892e057c27243758aba14fa19dc4b306760dd2623c501188d334e016823099a3008c17e4c0b8a02302a667c2d505ae0d3a1bac37505e12ffe1a184f0877311b41dc44e78bf21832234c16517fe188a09cc04d02720632063c0c3018e00521f1c3b30a3e0f2420c82e909ce0f8c2348bee999b104420a83c90861332e10b81ca9993065c0e44cc785aa0b641be4cc5888a3212661c51b0a26124a660c57f0b06124a65fc44f18e22fac2314cbd8572116c06480f48913122423f858699770bd460d851b0b7532e61a9834b099e0c2a65bc2b9017203c265ac45b017603ca659c3891963176c32a4caf88b602ec07a4cad8572031407845ed8bda19c2273c4e705fe0d22597c2b50b9d289e5978a2706262d12655c30f063a2812654c133038d072e25c8128838f072c14c81c6994f147c1be4ca5878e1682651c133048d30e62e085df04be30e2650c58b1745327e1bc85b8993b115c20e846e993707ac14e4c998b960b2264bc27b1825050e01c8142992b0a8c08982630409324e09a813d050532462d585df0b81323e15882c4991b17241654c8b8886117a644c4b9096a16ea34ac58b04ca1a543344c878a360dbc5e4428d851a080a642c35706d9320e1ef842c990316241254c7f827a2f62621c453188531f62c58c7b8556170256dc2b115b531e615882c898ef06841f94c7584e60b12639c6170d3131c6227821e8d430f1c2c583d50d421702637c52f0b8531b62c585aa98d712cc1794c638272090262fc067012e00522d4c58d0b82177c2d44c538b8e3022621c58b0b81310608e8c3d0b6206b261ec11d043130ee1e4840c987315ec2d549458b1616344a24c3588ae10742384c118072005223ac3bd08e9302629085b897f3185c22f4bf788b22e725f8c645070d2f5622a8357172d2f262b68586977b14c42e146578cae0e1a5cbc5c30c8a0e2a5c9c29b0359195e32285c48c7b16ac2efc5d90d4d0d6e15982c8852b16442e0422188aa087e156858d0b81068632b86aa833f0ac413682c4820b04cc0e140af807e2f3202dc3350c79000e08282cf0bc2177c2fc854117f6045c24a82fb05fa06840cf8221043e02bc14a800306b6016a5c2c03717252e0e264812e9703024408745ff87be17fa058c03b016113d62ae84f496ff12ec17943f7894e0fda5bac56f021d2d8e01e822f18992d4e25c8217024d2cfe40a839110392c86283819a957300640244a35891a12042c343fb87f60fd4220402b805628d40418ab88673129c5e4423f895a0ce411f443b86da180421d4aff82ea2fc221ec4c5087905fe0bf84af14e30844093440983fe1022252c4a705c506de26781b68813129408c435d86ba1422122c1ef04890cb61a184f8836f0cb4201402b96ea1024015814b036e2c84075834716fe056457f8a5380660142204c02b029610245ba402b96ea06dc59080eb00562d4c01a833300a500ae5ba81b7164203ac01584bf09922dfc57f83470306015e019805680572dd40db8b2100561a745bf402b96ea30440158033005e2bfc529866d0a8219d426d8b63068a29c41888b3f15d70ddc1ee82ee94e32dd4608802b00662bfc0178a530cda150433a84db16c60d143038609003a06dc59080eb05fa0f945ea842e80572dd40db8b2101d6014c6088b75061a0d1419f8b63167e136c015867515fe15040168233025e294c0d78c2289b7154c18a84e4881306dc61d8b2081c303845fc41b788122d8c5fb8b75036e0d1c0178c5c881306dc61c840916ea06dc1a383c088132f545ba41b7836e2bfc01984da84470b8c5de84e4836f2dfc5c28b7504462d8c23683450b4a2e0c61a8b3f02da136c00e8035005e2d4c5298311036e102226dcb7f16ea088c5b1834518b910265c0855f0781088e5ba85a5170630d459f816d0446154c18d86630cea10241998b5300562bfc33d8a53038300bc02e8b9680570c6c2a986630cea2fec5ba803303820bec015802714e2294c0708c088813102457584db15fe30de019817300a9136e0b68b750b4a2e0c61a8b3f04460c6c2a986630cea150433d8c2f14a629c401784da8813088c0b68b750b4a) (q (ReplayFast.packedGroup 6 0x14b447e4d558a5e35525dac2b5176935de0568ba89aeb0aac60a4d738c32351e5c88c4297730e7c1c3456b8ad616645dc8d468397072c0c34d618a5607326afc3790b7533f61598c749223095448844d185721342663c56b09121662164c2b50591305612f82c0964306f45904ba9855a164460f8294950f08d40e142a78a561752121c1ad095e049a100c2a7058106565d482008317001c0284145980a06b202dc05b028a33f40f782b7053a065c036818b049a09b410a85b51ae5062e02d814519fa0adc0f7829d032e01b404d8c07175e357c5ec8133033e090c0c5819509a716d42e74195856e07bc099824317b2332c2e785b1182a134c2b38cc68317026c04f85b71996062c3af8195150d062e2588015099a00c40c54cfd813e33f46b087ef1ae5358667e8d609a9334841634cfd813e051415d805b1ade352467e85b51ad716ec03686cf0aae332267ec7ef0aea33f46b54d49828a35bc02d8d48943b163450e4d738b9e35c66908a869abf357c0a28d6f1ac3016c6b082771a1d35be15982c89adb0aac5ca4cfd83ba225445a858d19fa11543488b9118f533f644a858d19f935ae4bc89410442356e2c6863c9a9316dc2c1857f0b7235243af81dd0ded352615d8baf198633546ad44d383de005466084d31a9135164cb8d45134535a6002806c9acf16142dd4d65857635926b1c7a70a5a1e2a3f7c7ef1ac535960288075006203c26afc05b1abd354602389ea8fdf1fbc6a84d638fde25026b0cc1302892e2e68288a303c2261a10fc2ab08aa0b045c5821e9abf349c428c851114531fe0628c7e90a3076c4284d5d807a071a6adcd4b013634bc66481c7028200526acc133030d352e086810b0389352609e8c7f006e071a09bc137038d34f62c885c49a6f03140608014989b313401e81c29a1f343c41481e110d1343e0ed81e5118131360e481c309ae31320a2c05b028a343a692c30d00a5348610a85b69643018c5904145828a09dc5694d0f80b614d45694d0383420fba1e6c3cd088133f62ba85aa98c701a46944c4188a6164414a83c7015a31da5e3c03f01952e5e15c8c6296d307bc67e4ad39a4a280647381d513e7074445145b58a3e16ea293c26b008a035a275c02f00a1134622d80c901f108664fe89f302d228020a2c13b03a2074c414413b906e076c43c405b80b616ec290813b0b6d04e605480d480b708540a2811d00b633e42d885270a2e14840dd85830afe16d409c809f0fde2a1a09cc75f0eb625c44c3894109260e9c09b81870b1a13ac26683c316d1016e02d8d330271065613486d2827716d42e7413980b616d4612405b842a027c02d813b028a148408e81ad021a019c2c281d5027234dc2188a828277051429085b90fde086454281d51a91016e10a85210b6a1d6c3af8145023a33e40d68299032a134402d813b198105165e3809f028a16d45694257842a16ea0f9c455172d05165e381bb178e310404f8d0f0b6a095c68181e30a4207cc0a2425790a21ff412b89409a1f0644028802f0066070a620c2bb178d02f605e8c7e978f16d432347b18f62214413587fc8c8f343c69045b58b6a09dc1628277052e0a6462082ca8b6b14d42da82b304122e7a2dac5b5106e30842e486468b6b2f1c164853505320b0c2da8521178d16d66a585b49a3f122c2478538987b17246044bc783a62f1a50ec58b12b51b861888a1c83e71b840f94c2783de09025e3c1e5121528e607a803701ed191e0ec81d310d113a62c58aae89a328e408e805b0c8e063c2688bc7007213a2323c2c500b61d6c3af80330c8e309c611cc2301e1309e0478d5308b603dc02e80c68c8f016c1628647184e25044738caf130625e42c88a7b8a622aea51cc2c51a41016e16288e70eb61d7c68f811d030e016c4a081ef048630f4266856b095634f4249405b858a239c68f811d030e061402d87fd04b629ec0ec81b1130e28e42778a3b805e014a02dc2c511ce347c08e8187030a013c4b388e7195e260c02d897900e20be46898a3a9a3f0b1468f4257808a095c4f14d57855e310a6aac5311359354e01880ca9aa3096c3fe4535856a0b120f9c1210a6a14dc0f944e9807a03c210cc11d0432063c61381868433047427485610b3215ac10c4c278066309a323c0330c8d318e0628c629a9f114c0a4451d85762e7a090c51d0241353602380d69a97084c0d64d498b1a236255ec52f0a7e2af26a3c137038935161c989ac9a870e9c4cf4d418a3e16e25dec455177933fe07180f48d5b33fc3564d3f817e0c042084d3d832a0a72059c0b7016534ee0178054962b0c6458a41f183e22e7a697c0751a5d1c2e07b805d1a2d04e60ea8d0f0e1613bc09c8d28828b04840a247ef84d209543f747b184ce09a43d84d39818e03d269bc2690fb134d61af8d169a6707540f3890a9a630a6c56f4d2f80e600520a2c19109f607240d6810b00ba00e408e8145173e122c0f8801483e72e7c5d781f3092534b6052897e9a5704d403a81c69a53026c00a4d2783c607744144adf975e2b7c14e4d2583aa077443c4d2380760d3a690c8e71a3f074c4284d1d823a062268dc1f30539346633f85fa9a2f03d407b803700ed3456028834c9a2700bc6114d11801a032a687c1e303aa20da686c379154d15c62b884929a170de41df43fd86a60ff41a44d0980d6268a683c2e906f9) (ReplayFast.packedGroup 6 0x14c242860d1b8f027c094460d85ae15145878b4b15320afc16a8b27093606745a8855f0aca11ac5a78b4d036607a4306867d1b8b36bc1b183ba8c830b5c16a864101192b660058ad9145d33ae57281a316d533066608b2d06222d5a660c315061e2cd2566cb5b061e2ce2339c1a30ce610f2519cc4f07a528be16a82d7145e2b34186848b090a13c416a82d7145e37145668567146528be6e28a2f1b8e159c16b82d5198128be16a82d7061a122c2428ceb09e228ba6e3c2d705aa28ca6e2c2d705aa371450b8a1f061e28926e2c2d705aa371418b831d164d371616b82d5165a0c4c5a14dc3857603da6e0c2d905b61164220446b85b20b6c23584409b7f159c278468b805a06cc345843c9b7b0c346ddc48b090a13c268ccd1918651b8618f86e09b730aec07a4db7891612442cb4775873a1dd26dac05b0e55335e226844b0f0d1e063c0877507461e3a3c0c39107361e02004c00900ed08b618f849b19ad08a6116822882cf11fc243852881cb00cc072401f803e059a52ec54117f6297434b4167802e034c0b380489aa7037c6a9416394ea058c4f54a3f88b211c24eac9d513d601ec51f49d5810601f44ea466f894218860d18161022d143e3108470870319fc2874027804e0e04337421b84360f9466d4db38706168266bc6770cea19e45e08bfb0bca12fc00c8c491b5a334466b82e3078e1144329c357088e194a6d8c5310a5e263a27ac4cb09e936be27f85470a2136b600f80d3157136ae33e850c9b53126c18f8c489b4f303c539c3e514e531be2a88c6e8a7714ec6074da5811e037406546278c4e31226d1c52d11dd125626080210cea19e42a08bfb0bca125417e80ad15730c7c55c48d78b16235a39dc58b0e751a36199868c93ef13240a689f70ce719cc66c4da182b200b452144e789ce07a26cfc1a3022d06c601281590362290a26bc4cb09ae062217dc30f06ce127c17d800105c513de26784f6948713045214a8785362a1a6cec44319e5366e2978bec840309541004d1188b20ad407a42e58032127c1724b5f84263012519ca3316a11a063408b50946728cc1898b3c8d032cf41878b5e825b04b43404c0f8992303a08dc01b023518ae6888c7a825b18ac0964ce9889e33a267dc2b519f535de0f68d769b330b042e984669b2f17246a04d9585ee0e2228ac4670ba635d21aec51506b9148e2918d938b0216ea60ac29f1829352e22e8ce58b9e339261cc2af13f119ee0ac867a977b0abc5de4003805a000a539c03714e50ce600d83389727352c5c946a188a61a82526c2ab187128ae15688d093af285c18d8a2e80ff021403f89d693eb28ac03c8a4c8f570dec3d549cf93ea273c0438a3c9b23280c1888a0496132c241898b109b1f2b34660ca17198228ba0fdc47f03f5344668886aa99d333a42324d8d889e31ea006c00d00d90436084810c930f04044c34d8985562fb26c3c0630539361618f8b2c9aff0b6c248848b0b321052566cacd166a0c4c5a5410d821a06b2675cacd142e33061888a1e959b0c6418f8b2695931114221896c958f111422188f29587110c65f49ff842a16d23bcc44508861de24fdccc10b7527e62278cea82af055c4ff814d13f1055e0b18157158d1b8e0ee81d50dc527d603d808113d112ce25982ec8f5712cc17a4055806a015210cc44b08c5057e3d582550f59053e0a789f502be054c0b5821893eb053c0b8815d0431057e4fa815f1585053e4fd8ac9029e059c10c4ac995de054450549fb959a2b240ad89fa9a8b15841a64d3d806e00e46134d3983a22392687cd091a1d34ce20084269a23185c2324d0f9a1e074c0e888229a1f21bc0ed882e9a1307740ea81e3103d319602383ab064530960ea81dd0f692e2e22583ee935f0014688498781fa1af23d1c491090a161a31dcbef0b6d0896309822484ef09cc13b810e8ae70a7411c85728317062c6a94571974e15c42204573812a15cc0874221930e08842dc850b171633940f38067012e02843d187a71a1226bc0598447135a35fc31d8bc316ce242c6978c6496cf11540388d868443261c11080fb03ce20724c3cb8b0b7206a403385b71842261c6728971074e1d6c3af8b67041e0a7415d8c2496cf0ae469b829d01e207d469783bf0a7e2d9a682c0971a5e32da2efc5df0b5933ee22d8d388a2701ac49342218a26088249ac2ad1a7912c622d840e8443343c258805b19f6341469981e7126a257c14f8d750c322e441104d33832233941558d81020a01bc0f3852b134626b46a28bd49a0b34cc2584221844226b267dcd05096115ae14f82a11115144e0358d84896315ac6108cfb1b1235044b885b90a2614844a0858d0eb61d7c6c685370ab225e425883931549363615d8cc980da1b3c6644cfb8ad630846c485b91a82148403686cf19f51a2634481c49b1716242d54d898b7214845694d35887e34d2646c27b1919361e2988d78957b0034053456b8b6e30845c58abd1282163461282bb032215ac5604abd98422e2c3ad875f05722af40c8829d020a07d46974abd930e2af44734b8b98422e2a6c2c3bf1a8a2a9a2c7c58f0b55360e006800700ed089e12882269223360c488891e9b07097c12989409b0304cc15b84fa975b0aac5d64d7f935a32144d14d7d8a5616f26bdc29f1ae934f62298d3c9af30d5c1c9838a96cf2d9c6aacd551216)))) (q (q (ReplayFast.packedGroup 6 0x162c55243a98dee0ea43b881e10de11a1e2c58b6487531bdc39f8dbb07521a1a39fc0df001631721d4cdc105860e541d4878e8def365c31046c384e6323a35bc1a30aa21bea32fc35700e30abc298807103e5155618a83211425004e5d3801308b20b0a2a1c2b901e90b662e382779a8201b2103c65f1745004e00982d9040e09dc22286c30e9109de16c8013040e14ac39f8987089e36245f684650e921bdc332855509a22f0c0378d790e9d081e050868305b21de4009873f089e0b6435b4013891e122c2a18d1f056a0b640088c21058a155c03682b5090a004c2488191035a0a741038277024d1b0e39f82d90a56113c15585c30d56185c67786c3088a117a13ac27518251cfe16c8733874a1dd237bc2ab055a1cca35bc45f0aab14ac332866717222f0c2e185bd05220aac3a487590e9e0d5c671838685b70b5c16d86b70d9a116c064841486fb130c2e142d98e7e0d8c68f8545091e122c16b82d905aa15543ca837d0aae2ccc5a48b610dee12fc24d875f011a04940a58223003228b40b9854315ee06bc6d047959a3e1e2e2af85590b711d7e24d801b02ca088a39fc38f08ea347a087c01309222b6c5d8810e8e770f7c2db46d38916121416b800b05aa1b4a395c58d0e751bde16b82d516662d241888b608da713cc68a404f85ae0b541a5848b090a0b5c16a804f0691139e1d784e68d0f0b5c16a8687144e0c44345c31914291a1e16b82d5164a1b845a2455585b20b542ae855506f91a165f18ab08ba7174c160468189de014a307c0711af118361ce874e858718343af82c30ab60882161c60d0ebe1724307860d0ebe1a0405087950916004c2488011013e01b439587a30af616ec56d81a90e7e1664087858d04a60a741618b228c1f1e9c035860e8d031a04306875f091612445d385c90f4e116c3c58d631a3e1e742cb839f0b162dec5b28be31abe0efa340c60d18421d7a306c6810e56027c306468385ae116c05d8cbd1afd183630680fb0da51a063068ba7089203ec22d86d30f3a02842c58a4d0f2919f62bd8ba48c1b2e9c6da860d0cfa17243af853308b61e7233ec60d002219ce2dc8d410c8314840364621802201b22a3c5471612282a306c60d0f4e183e0f086f68c1b1e9c3c58d1f1ac60e7c03583bf154118162908cf88a670aac299455b8022365c2e48c0900d9151e6c88319063e2c0a299c29f1ae635d227dc5cf044109060f7826d05620902273c39d0f1d13761d2846489872fac22f447585b20b54653446b89161214279404f809e13ca1e1c539038d0afe1598c00836b12846cf40df945e0b5c16a8ad90296037c0da8cc102f60afc57883c30d0215145968cc10ab615845668b3706fe13fc27343c381be0b540da8dbd19810afe16a80df036a3304186848b090a13c406f830f036a0afc5ac82d519820b5c2b08680857f037c0da8a2f15b20b54660817b061e2bd4264802d030219040a5800b00220b840f485f715c629220dac3c315b228bc0da818115d2037c235802d07862b640da82bf02960b5459e8b7705c217dc2a0843d16fa157468f446b878628bc56c81b502f62bf21e1c1b5061a122c2428dbe85c3068c66c41e9834627da0dac2bf01be2b640a58a2f05aa07a41e1854508d62cd45278b6b093e13ec2af8b6d098613fc1c281b509ba139c23a868515f20b842fc817702e62c6c3108ae489f72dc4235c2d501be0c440f48a4705aa01f454643c381be0c3427d8311078507a623581e909f70c346e48b7088d7002c008807701be0c440f482d508d6347c59c446b835e0afc16a80df06222cdc25f81e9061a002c517805315b2052c2a384ff08d62bc4016812f0c0a1a1c29982f90f42125e15d8cae88d70b5459b817315a2068c67c86fa83d3002c51782bf01be2b640a582d500221514235836300ee06bc27d8311166e125c3068b390ce605dc0b98b0715a2068c6d786830bae183c08a825f03d119ce59c84ff092e12fc0d7814b15e200b40978dab0c0518362af8b3c89f70afc008800b08d601dc2a284fb0abe2dc227dc2d5166a0aec1b1830d001628bc0298ad9029612145b6860d186e13ec6e3460d96d6127c5728ceb1a32336223acb6b09fe052c273853315f21a140b9867d19d630ca235c30d08ea11ac1dd44e789861a2a15fc30d06f20afa1e1c2d5078211ac59e42bf857e0f0c2b2847596e2037c18882d516790afe2b183c281bf0c3416b8a2f15b2037c579817b16960b54593831b16860afc6e543c3878611ac23a42bf85ae0b545938a2f15b2037c579817b16960c6c5a1817315aa129c00d8177161e052c00882bf0c4618840ce8dce857f0b5c5a882d7145e0b545938ad901be2bcc0b98ad502f62d2c186831b168617ec33f84a70abe15942358b4f169a068c6e240df85ae0b545938ad9145e0c34005860d15aa373415f8b0f03062d2c18d8b4300a60b5c16a8b270296037c533802916a2157c2b28b4f0ce62d3215fcdcd0c1a2b6412682d715aa04ac16a8b270296061c27382bf1531139e2a284a700362a640448b430aba158c5a78b4d0366068c27386209b9b0b5c16a8b27061a122c2428dcd16860c6c2788b4a9b9f01b41bc8b4c8c1b183416b82d5164e2b64517818116960c6c5a18dcd861a372e16b8b511b9311ac1e0460d85ae0b545938ad9145e06045a5831b168605f40a5830d0016) (ReplayFast.packedGroup 6 0xadc0c8829d03ea019c00a471782662f7a383c3af073a22da37ec3af073a20521d1c45d07462cfc40643a387360e8c403460d839218340e146fb8aae188237bc2b519310d7615d8be8854f06641ae41418282071a105c6f712be0a9c4a181010df6236c4ab82bb0dee257c153894303ba225c035819112a21114105829d0cce17a4662850b041e16ea37dc2a703aa250a373c2bb0dcd18061ab83930bd618042ed808b06d60e2402182dd05ee0d3a37bc2a712861d0436d82bb03aa236a378c57b0d410a9e3a0870712be0a9c46d86f70de21992153c6fb054e257237dc74108f201cc35e42a78e821bf4153895f0db23442153c957054e1bec4ac46fd92ae0a9c4ac8ce112be1bee1ce82da854f1d0404e82b50e46255c22c895f0dee19945c88bbd11b61a0c63080a108b6032c01e895d054e071a37bc6fd0fe20ad43a086f712b21c8c224845b0df6255c38f871708bd1c8e07b8a390c7d1c7e37e87f10e8201a435e80fd12ba1bec10c46f78dfa1fc43a086f712a201a435e80fd12ba1c4622586d28def1c4422186f708bd1c5e1c889508dfb028467b895912ba110c22587170cce1bf422f47178c9602844ac84430142256467b895d078e027c489857b07a91c4622689568e0f344436c8ce08dfb0e744ab46fb888a254407e895d019a11742c5859b155e2f8c4ab85bb073a0de455246f78722255a378cb91177a255a373c45917d2002407a46dd855627e236dc45917d203d436cc05d00111b5e01d8bcc80ff01fc4fa46d38886118a366c3c708960fc2363c7ab05ea12dc2dd45038a060184184400980122e1235ec00919f51ade00489fa8c77002431d46b5801234a2358c0091a6d02ce00480b28d5f002468246878012318a341c0091a5d196e0048ade8c9b0024698463f801233d2310c009172518360048c0a8bfb002462f4597801233522b2c00919850f8e00483e289d300245e244e780122fba249c00909250056004801487ef023c06c83f6892317bc0c44485806a014a234c551093e006c0d1846885af0b5c298852d12110b5e47d852f13550b566d88da311d50b0e01880d900a5031e00480c684170e745c4410f940a282c18a8a06817302e43d6825f0f5102e613282691075013e14f851480270eac23340098416043c24282d71532013c6e082c30d06043c04f80b90e4e1e1c004829f090a004c556837f0a2902e60278dc10586043c04f8485001202e429987228173013c3418cd7090a00240098443078e118c55689bf15c219941c18b91052a31ec39a83ed01722962087cdc1009e1a0c213804f01ce027c6e082d705aa1e8c2db85bb021e15946a244859b821212245c58b149912161618101001111d6326863e87532fac23340098012013c6e082c3014217f43aa86830eb21d3c16dc58b0239082e050804e823b114c1e3844308be19945c8864f0b8216f41f782911b65013e0278dc10585013e027811d090a02945d3860d08ba0024245849108b6165c3ac842b09d10476004804f023a113c306820b08c6119c222838f08ea1d22105c009009e2e9c08e86670cd217a42ec845b0eb2162c2d5874f0aea16d42dd87490a16331208ec60d0012013c3b283af08ce11742e786690bb200245d385b708b615d46368758809f1834273804f1b3a33cc2338779071e0ebc23a8798809f113c3068665172231ec6388ba705b6113c3328b9118f616241558c4318e209a431081dd03ce07540f1865b0416013c1d4811d0db9082e0f781bb056e1b6414e813304de082a32dc45b0e0d139e30680a5090a1884233838f073a139a310c2ab002619943388b910bba31c416081dd03aa078c14f86e70dfa1c446c086da89cf1c7c14f851509ce11d4399460d8012261a2fec0090c19047608e86048ab70a7c12e82c089bb320c2db4485890a002413482650e2d121600486bd04be1ad20d4c45908e5043e2e78009890a028404f87a3001216ec0d482b5021d12160048dc10586121407e806b1b820b0c2ad87810dae004c24584910d8e0efc2968ba708b6165c34386cc890b156c0048dc10586122c24882b500d61e041df8ba708b6165c54e8aa5085e1cac63a86d28293113c0a442db8b12162c16d446b875e0abc6cd40df889e1372008c4c318e1002e29685d48013188400580090b761e8c12b853480130de4004400b8c42156c005801101be0144004837908d616ec1ef8ccf0cb5037e6108485014a04a40048379174e037c2fe83b300223704161848b092216ec1ef86b108b6165c3578cfd0e562dbc01586b715cd17f6004855b0cb5037e004848b090a159c5ff814b090a04a41e780111b820b0c245849105aa037c358845b0b2e1abc67e872b00562b9c59d81a30bf91abe07e86ae8dd3162c5bd46b18d861ba2357c6af03a21ac2374c48b0922166422d872b155d196e6e083c082c3196c0b08165029a2bba372cc7117d6322a247ca3100f22942087c10f0539004605080090022027c03683790f4616ea1d4cc710dd1013e638874280131b941d4848f0916121416b849105aa004437b804f01ba039c1a684f3192e002463046e58752370416186f10d5e1cfc37b86fb174e0ebc22486d308ce19945c88dc10586052463886e519fa1ba2378c6211b820b0c3788d9701fa078436b473f9b8203f416146f183c21bdc5d3845b1b820b0c27387a11b6e)) (q (ReplayFast.packedGroup 6 0x874123884681c3008434e89f08043007c53f80eb004205fc5424021803e29fc010802d152600644e0815b014629e407280e10c06181c5e085e50c12012455780cd01a6296c04783310bfe2a6c55f8c0f06c2128c22882e318920d5c22383d1040d039601680e51525038600f8a7f02b600840168a9300320384312862d17f6179c0248aaf019a034c08c8a5b0662369c54d40e181c22a6c0778a5b06622aba077c0e11536007c53f815b004200b45498019043a30bc23b8107098a0b8c0d78abb188e00ac1b3811681c3028c53c801f14fe056c010802d152600643178b8314b606bc07086370bce012455780cd011e17fc55f84a318920f3c053820d023200dc07740e1803e29fc0ad8b83035e18bc607836101c200ac6238a7a81c311440168a930032270424f82e505c60f1c32940a38146007e0168a9301c205ec4f8801f01cb0c4c18e81171535007e070817514f205ec4f88179150a042c00f85e10bf20454086401f80f6007c0724115805a2a4c070817514f205ec4f8801902f22a140a5866f19b200ac0ce83790d9e0462070c0e1024e27c2070c11501c1049e6188aae822b04542b38ac0822b0cb4557402d805a045455a4057830203aa016c057005a27c419f8aae805b049c0168ab4824f015c0708337155d03ae0018a7881cb296c36c8a4080af1a3c55f85a500ae29e45bf83dd155d015e54280570d1e2afc24c80e501d6000c53f817713e2005c55783dd05de31ac1b1802b036a15440d185fb0bf219fc33b851108f61392075c0e5014605dc07589f081cb03944f8800314fe049c075c31901d5049e0018a7f0216015c3478abf155e0f741798c6b10aa11fc240857b0d6e20f2072c0e50147000c53f40578296015c54280a314f205ac0a989f101ca29fa051c4bb14e1015e0a5817102d205744f88a7914fe015c25d8b7f0146049a098c5ef14fd03be03b80ef1b0d043607089f081d717bc54d402d847e0382001c10d152600b44f880031536337c1948035022204ac075410d8262043455241318436290401689f100062a6c0a68131157602c41868335156a13042a98bca8263086c520802d13e2000c54d814d098a153c0988bcb156a0cd4183413180062a6c01689f1006a0c3418d8bd11569043610d8a41003600b44f88003153605340db8131156a0c9431185f70a82043419cca5b0d1a2aba192c19d034600ac170c3790d9d086e0018a9b005a27c401a811102560204552832f17a603ae0758aae825f04c455d4117954a06dc08c402d805a045c55a402d825e2a4c253802100062a6c260831f08d200b41188087005606bc55d8501154904be01080031536053408b8ab5098204bc21e866d15762904058832501c104be00b86030a8217e411981b5061a06fc015411980f6290208bc003153601ec52081b701c3021c552402d829a130418f8b990a8208ca001c003005a03844f883170626046455240e1805a0c3400184c9029a045c549801b061e2a94557869d150a038430185f9036a3364204802b033a2afc2b1837902ce2e6a070cc2f01c2296a08bc003022b0cf4557402d800600b44f88115154a045c08cc23f1525045e001802d13e20bdc0a6821b05c100b60438aa5002e000c0a6823f1526129c01685f70c4a01ec08b84a517422902016c4c9005a150421e812f157606bc1ba4003956a0ce408c89f1010e000c55241198672045408c4339956a0c5408ccaa5156a000c186831115262bac5574003893a1324016814d138204644f880170466150429e8b99148206bc02e8077006e296c52e8003009108ce00b849d0bee19d408b81e109c9046624e84c9029a07fc2fb86250cea13942a8802b15820cec549801b19ba04642bd85b1157d07fe2a081c10cda290208ac14d0466290408a8ab5093a136c0e08674822b05341198a41005e07042fb862506722a4c1a081bf17ca00ac0c184a103462a1408a81ff0d1e2afa10dc4c9005a0fdc30186310d2e086c6074307860e0b841f5c0e1155d0b8654d82e10d3a2aba170ca5b029a2704542862f0cc20874301853b178217e41f483eb19ba129417083930e45152e2d28a8485f70d9c27f854b097a126c1bf870d05f636ac318470d89fe18a433f850c8c4f0064313470187ba1eaa306c25f04ed07de15b829b03ee1832375c44f18f91b8e0b88dac8dc30c6c37046db852e2a1a35cc2511aed1a965d786da81cb05dc0724027862a009a08dc4a70235193614c864c8a070dcc28145198a323402098c32f0261000e0a680028c83094c31e4633935e01b22e9c0a505dd172e68685b885b30b6442981dd10550b660f381e1104509de2e98462821b00a421e8abb0c662aca007cbaf05721cac0868baf04ee1c4c00786a505761c045de874a84ef1cac086872f04ee1d6c04f80a50d7203f439a400f8c2219042ba810d0b961cac39781ed001e01ac37582a304a6080a007c00f05b1190600785bb0b9616d432045cb821a1cac39f410d975e07540f3810d05761c32086cbaf021a0aec37142d980da0436290810c84ef003c13b8c5305b109de5d782bb04ee07540f3870c84ef09dc2e585c70e7d09de61082770e7f2ebc3b081d905761c0213bc5c704ed1c5e13787168e6b2b0c3a847338766341a395c2b5175d09de0078c5304ed1c9e55783ed14b11c8e22383570875089e0f682268e3f) (q (ReplayFast.packedGroup 6 0x8b6167804701f627ac2428a988447171c238421d859a0b3c02383228427088c109841d082e087407d86c8843b079c1b18181059a0b4c1688447045a03ec35f83a10b8e32ec36285b91392115410e422d81f61b52109c1e706c608343cf8213079e171c0c0842d059a027c65d872501d2097c58542138446084c07d821a844708ec11184170d4a0ae4116423b883a11645ce822d8b360004106858d0e71088e0c0842d03ce0b341678cbd04462a5454485c707fe0094105422383ce0d8c0c082ed0966120c23f84b70b3216cc00085c70b1a082a10ec50b0875086e10686ca8427108c20e820d0f21081e28585750b7506061688207071e0edc0c0878d0d4a0aec038870e8303079c0c04207840e3062106c2ab0381081e0c082ab084a106c0e086cb0d4a03ec15c859b004a1ce20e0c2d3059e07020ffcd03188507062c58c4308a6340a0d7c58b035e05ba0dbc6510c960f4a0dac455059e0b442968bb883031bdc3a686f7059e0b4422a81b10ec614b41cf81808363116460e41af87de06ae327864883030e1c2ed86a90d4a0a945ca417f9ada14b45f8417b8f2e0294396417980d6077437a41758b3a19440ac417388b630ea0b8c04504c2035a0b7c3d7086a0f6208fc11f09da063a0b6c0e301f105ae2ba85ae82d307bc1378b97002905960fa801482bb04c421b807082b710d421981598b160fba0aac53103e5054e12a825b04a61f7a0a6c459029703ac07a414785622f646518133053616246be81c482630abc1ce853117d9037e22280de825f016c4914127969e0fb4536412580ce005208cc2971765003e00786d8822f003c3734115801e1c7a004c00f0011043600786bc8217003c35b4109801e15c2083c00f0c7503be00786b481d7003c35840b3801e02ca073c00f0d5d0396007868681c7003c34140e1801e18fa063c00f0b2d028e00780c680f7003c2b24057801e0f8a02ac00f09d100ce00785fc805b003c2734029801e124a00ac00f0029009e11e85b6804b163400040238b16000200fc41b185900662c585df1885000e11d823505390006000802d1526007c55a8aaf063e27c40738001061a00b4549801f156a0c4454d831f090a27c2000c00314fe00044f8807b148200e4085805d00ee0aec34181b9179d000e00089f1010e2a9400c800315360cac5574003800227c400f8ab5098200b454980570032270417b834f000619d424a822d0a822fec52d8a850cda33440718a731481000e0018a79000227c400f8ab5010e2a94637802b00f629040d582e08003006401980010056008c53f800314f2042400f8ab500ae00b454980290cf62a6c520805d096a00d435a4001803e2ad40118a7f0982015c00c802d1526126c2a884e5036219dc33a8a41178200bc0e0805d15360cbc5528ad70002131c52140238032007c55a8023097e0152011c019003e2ad401185530065008e0118057003200b4549801f156a126c27282230cea0d8c5fd8025154a0d9c0158aaf06662a6c0138a4117961b3c0d58a78804b009400c4023803e2ad40168a93003629e40b98b53024a2afc01580230a95015e00f8ab500ae028c015814b0249028e00f8ab502de05640b689f114fe2a14011c019028e2aec011805595360ccc55740238032008c019caa5004b0d145574023803e2ad401682fb1525006601289f1005a2a4c00f8ab5093600cc5e08da9079e008c54d801900aa03840758abf01de139433c85e501462a143718aaf1582296c2368d328147008c54d80e1005a2a4c00f8ab5014600ac072846914f103960118a9b005a2a4c00f8ab5004a27c40758abf00662f046d483cf0426122407240ef803e2ad40a5817102d62a145af8a788147028c075c055003e2ad401289f1005a2a4c0198bc11b520f3c2d28aaf150a2b0423680e908610396201811881c3007c55a84c102610156012810c8033007c55a80190aa62a9200ccaaf004a27c4019801f156a00b45498019178218d41b180548047007c55a84bf005a2a4c01289f1003200cc5e0863506c636a41e7849b02de2abc01184db0cc62a9402ac54507722b02011c4bf004619d433c8bfb0bca334455c83e5019a10b2019c6770c6217840168a93004a27c400f8ab5093605bc633807b157629040588a9b004612fc26d8aaf05fa2ae455283e5019a10bc2368ac0804b2abc0128a7f006630fc0128a7f00aa2a6c00f8ab5097e00b4549817314f211a40158177150a1694051cabf0b622b0202bc16514f101560988025803e2ad40ac80550056007c55a802d1526126c0128a9b19a62aec0148aa50ab20f04560846d155d00a600f8ab5005a2a4c24d80a309b500960128029148100960168a93003e2ad424d867b004a2a94118812e8053007c55a802d1526126c0588abb046200a419c4055800629e400f8ab5098200b4549849b00ae139433a854101c22a6c02a817d150a2b2c1f58a5a81c300b4549801f156a130424d805709ca028e0ff867480af007c2a88ab480431234294401f803e29fc075802113e22abc1248a5b068e028c02b801f14fe05fc5428247043a055442240a380ae028c5574057804227c400f805714fd028e18680a314f212bc07084f71535038600f8a7f01c22a1401089f1014629e4257830d005a2a4c1878aa509ea34ec55d8a41070a055400f802113e229fc542824914b6) (ReplayFast.packedGroup 6 0x2ef43cb806f0e0a147c1538141021506d616682d308860f4a0aac6710bba0aac36480ff0ab6039439040d58d1e31ac2dd40798556113c0aa82cd05a60b3c168807901aa111422f86650cce16842f483690a1616ec60d89c7138627141ef832b0861035636080ff0436119c3bb8671014a17742ad871a80f30aac22780790d8203fc10d8777014a1c6c12e855b0c3218745c885f11b1a03542c480a90ee60e543b38419096101e622283910d8a113c07f826900f105e6038816f089e1aec0bc8747036a07043a980a50e2a05fe132817e836b0e443a6417f888a0b3416982d108be199433385a10c2217a4145829306d2081c101417980e21aec0b7844f059a03f40bc87630b6a06bc10d875282f301ac0bf407182f205bc2278035059a0b4c03880a10f22110c1e9864b0cce117c0c0c39d0f0901c6168809719ee02ec0ac87030e9a0e74038417982de113c01a81b5043a113c04f80a104361c841208179030109261ce8782848301e41278cbd0e6d086e16682d30435087616682d301421e4410dc44314661b4a0dac10102dd06ae1c8878482df00d40aa82cf05a21e6c0b781b50da232bc65a82bb00de1c243c48455035508362ed86a9177906d60aa81ff01f61d720b7c1550f3608340b786d104d2096c132875d04361cf20b7c20d02aa02840b781b5013e1ca20dac15504be098c3ae8c8d0dbd05be0aa87a502aa016c3c982cd043a05bc3248bc3036a1e2210ec1550e5215ec3c9421b833e1ca20d7c3df035d08360aa820d03fe1d72106c155197a1cf415e845b059a0b3c1068a8315322a345588155197a1cf422d85cf0b1a00042028c4b08160dc42dd80f30a421b3a106c155041a0f74363870118a216ec1e584b700b6161a106c2cd059e2a241ff802483ff116c23c82b5001e03d20e0c445059a0b441b582cd05a609220dbc2cf05a20e6c1c341ab8a622ef4322838c830305540c08793088e1df20c0c443088a1dda0acc2bb01c603c201ac0350142027c0d581810382110c15682af02b106ae0aa82cd059e1e4c394857b0302056c0d5816e82b31cdc0738704806b00d40aa86d10302111436083e504361aec6cb86d50d8a1bf42c5852d05c101e616982d108c60874332828b0b4100d60ac80ad00f200d40ff820d01521d4c39882b901e2038401d802f036d087616982d104ee0a4457041ff815202b42258c61059e0b44037821d01c203f43c1839d03fe119a10ec0a9000e00ec01c802f036e029c1208736836f0b34167821d019e06da10ec2cd059e284c1ee8a1e836f2a241ee8a98835f0f84546415980f203f401a807902b20b3c169844b07e22efc334846708c611140d787530eee365c0ba41af88960b3c16983f1177e19a4231844508ce193c34886590be606bc3a380a50e2a06dc3b185b50aea07ee2c582c0836f0e6c3a641af81aa093416585c902eb0ebc1ce878c82b301e422582cf05a60fc45df866919ce118a03cc15508a60b4c167878900f21a9c5df815880f3114c2c581550b820aac157875d0e1235bc5db87a4806b00d422983cf059a0b4c16787ab0b7615d40d7403582aa05d41e783e5059a0b3c03c81b705622c9c50b8035043a111c3be81fb05c6014453180fb015a03443ae873d04e62c1a10ec2cd05a6087432483d285630f941e782b085c701a411fc0eb19b506de0aa82cd059e271c4e181b7136507ee0aa82cd059e2a3454489e5036f0ccc214407982ea0f3c1f28155059e0b440db80cf010a01e46598788836f0554166842b151905d61e783e502aa0b34167817503f6271c4e18429066606dc4d941fb82ea0f3c1f28155059e0b8c21489cb03f626dc0dbc1b7047d0b8e0ba844308a60b3c17181b708c60b341698a32836f110c16682d3059e033c0db86cc85c70b8c4e5833f13690b8e1938329136d05d6221817483f700d40fd841285630554215423f82aa0b3416789bf137608fc4dc4297989e117a11fc327085107fe321838882ab1bdc0aa418182ea0a440e04155847e055416982cf0eae060435d845317ee1cc4156859103fd087616982d108a616820c0c15503021d1415886550bea0a5c10e42b1847e05543ab845305a60b3c1f880a9015a116415842e185a60b3c1688451070e32c41f742c184ca16aa158c5430e6105d616982cf05a2114c0ba424988ea0f4a11fc6f702aa06043a28249047d0a5e0aa81810e8a09261cc874c847f05543a68155197a1cc422a81550d4a0b3c16882a505761c0c2c685310cad08b61da846e82ff0784376415582aa05fc124822d047d05fe124823f00d605fc0ef86f284930924035826103ba1be2130c5c71a8109260aa8181059a0b3c3bf82ab0382171c2dc877b0a06197422b844116560fd4111423f830205543b3823f08b208f4106876d083a03ec35f423f830205543b38459047a01ac37782a1059a0b3c155820d0eda107420b86bf0ed609a4160861b0c9605bc2ba85bb06e60dec1fd8a88847b143c237422d8ee605fe1cb817e84270ed460c417f88aa0b3c168817e82ab084c22c82230302079c3b781550426028411686d48477136420141558426079c0c0845902aa088c3b7411780ce045a0aac21303ce0b4411d823d0b8e30641c782ab041a1e7c65a8caf00de0aec38781550f1908f6109836303020b341778b3c8477084c0c0822d042628fc0f385c70da9))))) (q (q (q (ReplayFast.packedGroup 6 0x72403481ab0456029404e852300aa04a415380e302b232b4018803d038e2eec5c0865b09960b140c48282854f0cfc07e87c303a21f5a115c0290dee0ad40ca8135045606ac215833b06821b0c601859b014e023c0488c61053a2c845bd834703c20c9a149c03113a908ae11580fd136214b44d4422b903614b440841c9839206ae0ca813500521bdc15a828b00d6019c1df81ab000e01f404182c50456029c16782d70a7e292c0178a2884572e3462b8191067106ae00a808f01222e7c611419580520ad46cb85c9187a19cc3678d69058e017c630829d04562f6a09ac195026a06ac0e0833a835700a409a86f70516065436783bf18c2037454e4135832a00a415a829300d206ac052809d0a460154094833b0682038c0ac8d2b026a00c45dd84d70c9a070a145c28b06e226c20d5c029032a1bdc1a081ab0d860a2c2cd832b000207841a34293832a072601482b50d9e01b4630805f0c660a7411582c4832b00a415a86f700d60efc0e483330322304c0ca8c57059d072617e8909135608344d0419580d61bdc2158195060e2a720cac9b105162a72014c029032a044415341958052314c179811185761a9204ac095038500a60e4898300520d84088806b03820cfa088c2e3120e0ccc14940298392260c197811103aa241c0148292822307244c1832f133e26a4106890700b624cc14982bb053e148430281910b76044414e857504be35ec0f5819483930cbc0e4833702020b4403581c11a722282168c097013e25bc4bb820d11ca0ccc15d80e700da017c14e8b75040b35ac2db41c9840a072416882e503820b740ee88b305cf0e7423342e5854e0b4603581c880532eac30284b90322048415d8c05053a33c42b780c70a3200a20e4c2d103920a9c073833085a3072410282d108ce0b7615586650ce22e442ee8d8d0b120a9c0ee81e30f860c9c413855b056e1c5c44441f9888611144cd41c9840a0aac227832f05a2119c3328b910b8614ac6c6866b0bd6199c2f485210b7606742a282dd0c0a064415d8121180a12e431081c919e20a740e28d811a5607e40378aff0632161c014808b0ad211141e784fd0a120eec1aa830d06da0dac172849f070218a216ec2d108ce19945c88d8d0ce217746bd81d5068a0c8c0c988ca840b081416e81c106690b764b782dd01be19945c886cf196e31c449f42dd86660bb2102c36711421fec19782dd0b6a15d44bb839d0562119c47286650cce19a45c886110be21764638893f05ce247413285af09be0a8c1328c9501ae08144278043022204cc0c442e7857615d42bf858303de2da432d8197027e03ac613824b049a362a16ec3671142113c197896f088a037c33286670cd62e442f481db109e25dc1588cc505ce239428582bb0b7216ec638893f05ba15f42c080c719910b7616e897712fa10ac16f896509de18040378ca90a6e157c1fe436780d60cbc29085bb12de111465f893f066a18140c882b7037612e46028be1018e360219ac33511c90cbe19782f306660d9a1b8c39f13510da62e785ca86cf0cbc1b3898303ce26c21b3cce506c20a2c1df85cf154d0d8619b881901f6260a19bc10101fa1fea0c9c26f03de2da45cb819301dd0cc62cd8001064e07742c6893e865f0cc419742a7854e0cda1a3c58d12b90d161a2884f03aa20d21a2c1e303a623921a0c341104e0784433434183ca076c45f433f917a0744483433b867624240f08876867707640e888be86730ce441a81e512110ce60ec81d310cd00462278010866f21dc0ea88a0866b0ac44bb4333812e056403380b2866307740f08984865f22840f388be85e70cbc17988e4865f07540ec8984865b10941d8432b9172224c194c44f0dc90bb617688e4864f1634449432589c6098c2d743238b1a235a18cc58d12990c1e1d78d4285fb265c29f82d715410bee22a8bac85e7079c4844035806a11f2177c2b30322315460942ed80d625bc10689768527077445e412183220aec0908d1b018e07c431041ab917a0ad416281ab04e60a4a0d5c1ab12b50b8e4cf89a9041b08345b342e1889a2042169c07501c10b461ce83a513290b3e04e82cd824a038c64982be8583027403480eb02b10a2e1ce828a833f067c65f894c85630e740ae42a783ba34e2149c1db10c90a2e1d789aa84ef01bc0548c60849f116411185c7183a1372124c2b9029a01745f442418b1a190210ec09d02b1086e298839117a906d62158ab0812b02540da42078a5633220e0c09702b201a405941b784d209da0dac03d019506ae2cd80248303065c075417f80e2003c070803b02e505ee22d80a301f105e6266816f09e505d6034801482df12ac25485ba82ab01840514141813a01c402e80a3002a01e6180817280e3116c1e480f318d2028a01ac03500e201e4365816f01fa113c0a0821b0f2105060a0877b02aa1e7c6cb851f0eae359c07f8725053e060428a4155889e05543328bc30f0a14b40db41558a8a05d407e84668283113c0d581c10f2202940bf872480f307fc038816f089e05e403c81010282086c124839d02ea0eac02b87688283040416682cf02820f3c05284670cca19ac3388b910bea17746bd86b30e3a35b40bd8c6500ae1c620a0c1410202119a0a0c6670c9606d436480ff055619c42ee855b0e42113c3328b910b8614ac5e182cf05a21e0c0aa8d6d0712) (ReplayFast.packedGroup 6 0x67c4b74153815a16445d1413781d605b2098c0090269041622e81b481ff065c1fe402d826604140e38137033200b2046c0e307c100d601a80ff057a111400483a5011a00a2090c18116d1035e1d2808d8b160dc2020c58b0db900d60208009011a00a422280fd01be19943338b910bd20a5401a80d70242162c1dc83a5088a321408e850b1ace24f2090c3a5014a2da40cb812103b6054c2c5813082a707bc13780eb17b104c6426811d1095048644f858b023a227206bc08d006a03f40048029014a037c3328b91074a11140988d5705b6238201ac009011a00a407e80df0cca2e4402080350576081c2ea403581fa037c3328b91033a03f406f86690bb217c433385e90c1619945c883a5088a162c6ab85d51886099443786ff051e0a242d585ad03b615d42bc8577097a16ec28581a506da0d646a680d7006a08ca055c1910572019c123829d038601d40b24041811a117402085cf001203f43428306808303f406f86690bb219945c88009011a00a4222845d008204840558307032615d42c58d570b5609ac41740ab8b160cd44fc40418012023401480fd01be19a42ec844f08ba0c1c2ba80410b16054c2d54041801203f41d2802918121484222800908ba019c60d8be301d62a344df8a9d155629641b28ae10abe159c1dd849f01560fa45568aa9061a08c454c804114f906766ab88c2823715d4183408d8012117407e83a501be19a42f88429077e2a74217842b17c60f7418683cf014a16ec5518a8b096a023466e801b0c5a175c08d819d03b61b3c204813918c1046e66c8171023510a600480fd08ba1724212c6850b6d108e2c88c7687cf19945c88d56870f0d5c2968bb7172a0e1c1f382910b39002e00588c6883f164408e43918d560e445fc44138b36008a122c0ff0489103e30b82f308cd102e08087ba8013116c00482ed0576167a085c5570215101603a807301dd051e139814687ff0adc66441378a6e04da1fec2b7181905ae0b585ba827b0adc0f7829d032e04f407743f783b207443e343f59ab631c21f7c39106f90fae22784c30b79089e054822685fb14c417e42e58e762ac2004c45b05ca00221e5c38d0fb5086e157821a844b0ab41124141883205021ccc3990795053615c814c867f03fc19f43e385da04d21f0c19102090f6629085ba80130f8417683d9001207744554009873a00221f0c3a500110f661798008820f1114221899c805b041c01685570b750f4623286710bba0aa2122c2691b31057615c80c90489002600483d1197a05721ebc0a301e90f4608083d087a7028c079437d855e14c41be43d185da03f43e681d10f750f2e1e588e903c221ba1e5c1d903a222921d8c52f12f505761e5815d07621aac0e8861701be237a1e5c2ab03ba0754438886d0b1a111467443b9997e24ea1d8c89d056221ba1ccc1e703aa077443d42478322091a0dfc419081d06b618281bf03590e5e0b784f087030e04208439598e21faa123c13d02ca0a7208ac2bf027a045209fc13f048d0bb607b82ec871b14b43e940d381a629a217fc2ff099a10421a8c351069612b45fe4385813a0492045c4670bda022a123c595048d0e061e5859885db0bb40044195832a1182098c13111c50dee1ce83ab12c504c6098897486eb0efc54e4373873a0ebc4bd433983ce07540f1883882bb08ac0ae833886e3113c315436b873a0eac1d7898e85530aa460a40bf85020d1454140b5817e02d409243678a2e28d42dd434783aa079c3ed4345868e054e0a9834486ab0d546ca436191a2094c461434782a609a412f87dc868b1fa4132890c86830ebc1d2897284b7096c421424584de091217ac47f099a0bd41a7433f8556156a19dc3af073a0e944cc433998e2234219bca270dc21a2c592433585560abc515432b80ce028a0b6c2bb02d90c9e46f82b112d50bf62978998854f0eac1ce83a5131108ae638893a818707d414e4009818632f422d806b07920274038805d024a002401d8441082a0c2424684870b31030e17e8cbd08b608ac03582a70186026c07b832700ce028c00a80f3007200bc195839d074a264c478894b0886163461c432b84d2079c23381d503c619943348b910be231c46a6820b105a234c2778d1c864f01ac65e80f7064e0caa198c39d065f0e94403432b9b3a037c40443278cca2e4463881d50f95030e22d80c2860f16dc2dd85210b9d0bf665e806b054e03dc17984670cca2e4463889391276234422281308187029c003806701ee030c17e40f788b603da17ec07701e50bce1ce83a512d50a2e20f8d3e845732bc22d809f0532028422e822b05162cba120c24118e10a9e22d82a701ef0aec07b80f500e6028a153c2a705db116c172c2b50e150b8e106881485bb05245de8814854f040415380fd00d61fd43e682d1841a1fda167c20d12310a9e04f8caf0532028422d845d0516173c115428b80d614842dd8b87035a019c25c8309179108ae2dc85b70a0614945e442258b1a307c638412b8d4e04ac112422980da017c14e8021841e2e042dd8483004107260c8829d0c422eec5c041c598f20a0a0d5c22917c2031c0e24007800e029a0cacbe702e104d601486f7032a0a2c09a80a1012e06ac0e0833301ce325c0ac8d69077e1b1c2cd8da501b6036465c84f917b906ae0148195026a2ed419c413580521bdc15a8195026a)) (q (ReplayFast.packedGroup 6 0xb3c1f2818b00320e8c2158374862b117418a85ce831711740c585ce86330c642a4854d16d50c665b9855116d9062e0fe800b0316095e03a80e4831707f40058c03014a0b3c1f281fd001611742158257062a09b46308a9d03160dac072803d007e0d440e34257862a0de412b431583fa0a6e609800a812b0a6c04a42cf826a07fc16742fd87021032167c1fd001600a40bd8008825b127c27f812d0a1905ee15d809b01c601a40bd428988960ebc2618d4e84f700a4176839882e3365c00c4169888a09ba06bc39d11c1018e3938a988017035c13d800b013e230c16480d704f6002c04f88c319ee232c2c580a11192233c1d7811d118d00566c18014801709ec0b487c901fa0b3c46783af08ce19945c8806303fe002c09a416980c60b3c13d8169001200643e887d70fb611141d2858b02e20faa0b4c28903fe04d41138168859f0b240314169814a1f540b487d2851307fc072831901fa0b82031c27b01ae230c3e6801900c600a42c580a511c623840b4c39d0239018e07e845d05da21bc04d828911c6110c65f88d109a22da403181db02d220ba13dc27b05fa0b3c03581d91252083449742cf84f60bf406b82c900d60b3c48b427b86920c5417e853504f6074c0e8882086930bf406b81d110fd0c5617e80d7062a0bb409a836506921f9c035858b075e14bc3f0844507d50d961a482c90fbd0d260358018862b0bf41b280fd06920bf418a836d03fe04d414883a91aad0db617e80d712310d2617e80d705920d221b2c1d10f6d0d665ae800718450d261a487de85230ebc148423f847e0d5e6898c6086930c5448c401580c60052193c53107610bf604f82fc8647185c30a8b8f08bd0bf606b832706920ad422e80a503fe10ac6a481350b921bf429f8357077e2d6c17e8531088a0c8a1abc13508ba029421580e50632166c1ab87eb0652203a193c3490032365c22e80a503fe039409a842b0a7e0c642cd832706af14c4374434986920d5c22780090fea00a422283a50986355a1abc44f08ba0a243fc87f708862ef41ce84c28693117400c8289069200a415780fd062a25d42c5844313f10d261768315065f074444e4105814a0412193c0fd0082254c105844308d50c8e2278d570d56185c197845e86330ad41368d3d19590c5607e82b086070a543f442e387221baa170c59b064600020fcc25507e9057622582e081af075406b810103ba21ac1f186eb0d56185c0fc846681af075404f815d07c60af422e83070b0a01ac08080190fa22b1c06b42cd875e0b320aec101057a077443982ab073a119c68486651722310c6c68c71005216240ae886c859b0e7447f4291873a24ba147c39d134d0a262c284d317e909be10c8d470cc907e61ce88c68343275c512414f829e07e20a9c153034224d2127c69f030d091e2928d9282a7114c0a941f98a8e215a0efc45b07a506ae2cd8a1d000104a66448128834b162c31e8d56833f0d5c0fc409981320052098c1ab0dee04c40d5819f08b2093c20b8222833f11642e38c5304463074239842d0d9e0dbc1fc869a826304c40cf880c826306ac0ef81a5026107e62288ca483bf06ac0ef87c7022207443ed41df833e077c3dd811103a21f320efc11103be07e43da423183c21eea0dac4470de106ae0d5880b046214842dd8247041e14740da4247815606d2119c45b07ad08c63e286cf001a01b402f81d10fb20aec07b8159053a1b6c4d741ab89f606ac4058813041a1f64104c2b303220a746098191056608245e782cc844f162c3eb4207832e01b20ccc199060507e610687be836b06d43ec41f38d5a31ea0dac20d102506ae615881c834b045c0c9419f83ce1fd20ccc6d7033106760f387ac8187064415b80c2833313542f781c6832707640c0c3470f9905c6297838c82cb07643e64131822e0b8c3ed4041889e0ab42c88165086a27e200cc0fd0012010400c845d0b9e1092020c0fd001200d400c8041082626844a68995073614b42e886a70c2625341568319002210dc0fc81f3014a01bc492822718c1010607e8131056a006401a800908ba0cec1df8467153a19943348b910be205c42158149014a0274020858b033101063618125008201d46564171856a0cec23386690be226642c582b1023a23dc4ce80a5013a149c0cc808d10b5046e2c583ea808323140b88830803303f40048035008204d4221845d0592046c363842b159209a437582ab0d4e1aac00c8bbf0c2e137c0ad846705ee0c541c783491315046e16480350012010409a811b030202942998ce7015a243a0c0c4350866059449c411b859200d4004813508ba02940c0858b04d21bac29986a70bb207742d5811b1105060605282c9006a245c2c58265030206742d58575032616da0cec40f0d31064e164889b014a16ec28d85570ac204a40e8819311bd0666367806d000203c402f8572830302ac193416b89be15840b54165852a02b4211404181fa0594020813082cb113c01a80090302059410c86651722193c16480a50b16310c2ea896d05220f1c5708b8b070625aa0c0c0350012060410c86650cce19a45c8864b0bb20a540cc82c91271066601a800903020b2448b858b04ca19f46ab85d50b5a16ac4b688df0a56137c2ba80ab0b76226c28d81290327064c0ed8d591091064e16482b9050e06ac695819700a90606164896e82cb) (q (ReplayFast.packedGroup 6 0x35c15b808d0186081c367829d18c208e401140c3801205240f0836a811b052406b80c3011a06040b88c7308cd060606182ef02b105c622e87ad064a0c1a0a4c0d7028b0ccc05e412d97d6037a089c52107b206446c0814481af044c06b81ff0032002c0fe80cd03ae02740ba806b025a05c41708cad00de0b3404580450d860dec41c40d7889e06040a48113003204b400585b507c600a406b829f05560cfc30f86170da6004c0cd805705ce23aa0cdc38311f1035e22d8575089e044c096800b01ae2384132824108ce234433286670cd20ae426880c9178618442ec806f0b5616240cd83c917ae0d5420a419b90de0a8c2ba81fd146a066c64d8202830305240898019001616d42ba8533001604b408980d70d2a119a0a4c27b022604b400582cd08ce19943388b910bba0cfc0b485d4822704b408983810fae07fc096811307021f341f18c2482270524164814907ca04b400581fd08ba14fc0c083cb0dfa2a841df83c103ae01ac18682e9079e02743da812900d208fc0ba8d0b152229dc4f7801d156e12840898626830304b456d82e082930f94096800b029202841b241498302052405e806b07ca04b41ec857506da0b8c4714181825a06941988180834b04b4563844b06761194332845d077e14fc4de8aa102d2079c47f8905033e23da0b4c8e90a5a23820a4c00b069604b60b4814902e204b20b4c12d029200640ff813500d6355c355861708ce0744383414982920f8c0ea82b1065d05260968019029216d42ba81a50015052600582b1025a052400c8467075e0dcc6a581cf116d05263328671172217740a4833f12f504b609681690662365c1ac82dc82d304b40ff813505620abc1028169100d08160ff8135056202841f38204825b0ac4157844f00160a9c19887f7025a0aa430c861f1722185c2e085891b3a203c198800b08ba0e54299813508b62f5c02b84d101920d7c03b803b19990a9e158844f00160e4419182a7100e11141e84391801200a4158800b0142081433885dd05520e42102c0df04090e460048029055e2b2413743598dfa0ea20ebc2b506b104b60eb88148037006c096436988ba0da21b6c44306da1c421c6c1e703ba1f1a192c5750649002600482ed01790e0e1ce8244826f07d409b438187c602f21bdc1d903c2079440f4375816603ca191c7f7006a25aa149c3e5052509de21a86a70d562efc191827707e5069613281a486e3112c167c6d308860b3a1b6cc4f17490dae3dd85330f850d963eb834b8a661f320aec019182e0572149c7d3044e0a4a0aec2af001200640ae845f0cca2e441be8add0b81086e474897b043625ca1a4c8e312ea086c4b6433180d602f20c9c545032505c60668170802703f400942f588a63282153c33102610a6e00588cc852f0334082403586c600d200cc0cd003106562218194851f136417a42538b162b9a11bc3af051d089624485ba839b08dc0e642058e22264a0cbc1330395039e2998028817b028405e40dd8152094c0f68224817b039c36780bd18c2036c29a40bd817a03740738197040a22c40e78974840b08340e888ac832f21d40ee88e281cf037400580bd00d202cc0cb813519ee039c4588975039e23e2073c39d01ce040402741978016065c102897511f2365c0ec89a6840b113c1ce80e71b2e31840378297177a14c41024297889e24142c5852d0b7a081619186aa832f040429940e791c6074444f40dd813203660e082bb01ce025c0368197053a2dd41028020817b0a5c3678cb5026a32dc06c800b06a20e941ce88f1017a252a06cc497026a0f1c14b844f08860264363834906ca192432580a901ba0364327866707e2117c17b838f06960a9a14bc1c10016113c2218099012e01a40ba80b3053604d422d8cf7196a32f401d836b0af60e642da8cc7082a0a2c1e2837b052e0f521b5c29b026a32bc15281c10016113c221829f0202183214dc1c10016110c1b5836d1b2e0d4414d82cc86db113c221857b0cfa1a8432582af0cce035c6454351889e110c1a8436b8382002c227848a86cb025c0ac4351859e117a1a4c2bb01ce025c03683d5032e15d414e85b70b761bec01043159592238c4b683ef12e90b8e227890111f223cc56382e2859f313c33e42798af609e214dc2af0de10a4e1cd852d07d509e6129858e817b15ec12981a4813302f404f809904f2002401480190662029408087f705b61fe213cc0a503fa002c072817b00ea32b4014810101fa1fdc3f487f9073a107a138c083146102f605e8099014a07fc22e842b026a07f40058c031aca026c0ac80e30242166c2c5848e817b07f413c829a813307f404c800a806f00dc6ae4099820a0a4c0f78271017a32dc039809885270a4c15d8105195e104c014429385762ec408242578002295c1f68a96804b0a4c2cd80250fd9071e149813482cf025414e413d85763134078410b838e070c265864c820b0b3c1f2810504ae07f4005831503761b3c0fe800b062a059c15d81ef180e04f40e3853702150c56167829387ca104a12bc0a503fa002c12b81fd001601a416783e508ba10ac15d80f1052603ba0b3c167059e0f94082416788ba173c0b381fd1806002a0b3c1fd001610140b3418b88ba10ac54e416788ba173c0c582cf07ca07f400582bb062a09b46308095180e14741a48d6702ce2d8c1e1434988ba) (ReplayFast.packedGroup 6 0xd3a010c1ff026a0acc04c8129002603f422e8b5d014e001c2158c61179e06e40108cfd03c2037a010c01301fa01440ab87a906a21eba004c0410566009404c801308ba00243678d69001a081c09a829d004233f40288159077e08e42c5807e8083009400980fd089e07fc09a86fd00821f6c1e587d3044e0a4c13b8bb68083004c07e83f6807f00ec01f8c60804b08241768135002601ac07e80250fb61f442228292804b004c07e81d9101a11140ae4011817a027c04b8011056609d40e44011817a0bb409a83310142002c19d8025158e2b6c1a8801111a9009619d844f03b2041c1be8351134d006e00980fd00361ffc012813501ee0592012c01301fa006c3ff802503c2102a01ac7f7057603ac0ac80f1013a07d45e787f90372320408e402587ca004c07e806b0fea111414487cd0576064428e8bcf024a038c0ac8cad0129006e00980bd014201ac1768135028a01f400d4023864e05a200dc45d077e14fc1a08ac9089e086c1a4845f0512199446f816911c227340cf401983f61a443498b910c220a342e040138046006401a80d700d2004c09a845b0081004e0118019003616d42ba802500d6004c14b82690186023201ac023004a0aac2278013052e00d415081b7048a110c1ce892a806b00940118019003616d42ba81f9052e035c0358035026a116c0348013110e21f422180c90dba078c2c48113104100d60118019003616d42ba80250556008c009829704d209bc06184431255009601280230032035c01a813508b601a4020c0a3013a05b201ac02300820f9400c80d7003601ac0348013052e03346cb85b502522464486857501d6030c126826b017204cc1278ca2804b113c011801901ae006c035806900260a5c6cb85b5123621fc48c84430da60e7465f8669121a176416d813508b6032409681db1075006e00d801300460a5c06b80250522119c33485f100690096027801b889e009400d8665172207740118013052e01144468d6d11090116011806b0031009601182970026035c15d844f0032033400d8665172200940ff806b052204d45ae804101e201bc0458045017e07844898147108102fe43e8147104102360ee88848037004c01182970da6119c1d789308027006c011833f0c3e185c233838f00260064227861d0bb2097414f8bad0a56147c6a0816b0ad1004e046801b0046006405f82ed089e0cfc30c861f1722185c63d858900d2004c454845b014606fa05fc01b0a6604d2046c023089e006c19f861f0c2e1b4c11b8cee806b14d404e824d0272056200dc01b011a00d400d81ff038d00d606b803500460b0400c40358036035c159802300320a5c066845d03fe01ac09a80a716ba1ae40488c61179e06e429a8035041609cc12581231aca162421589eb02c6021c42f811d10c500d601180190a6a07fc09a806b03c2079401a8371112100d613983711049006e05f80d700460064012806b0a8a0a5c06680350a3e16d409485230afa031c1ef83cf035e29d4555801b1559030e2c585ab0d221a645c8864f0c2e175410c846706fe056a05fc0250186113c08286651722008c0668019052e0d14140845d017e10c411583b3073a2a02061c0d700460064012806b089e0a5c28f85b5025215d40618135020a199c33486110bb21344064845b00e605c41ce889d192a05220b8c0d7089e008c00c806b0a3e16d414b8129018604d408284d100e6116c06486690bb205c444f81db025a21320b8c0d7089e008c00c806b0a3e16d414b8129018604d408284d100e601bc22d80c90cd21764333864b0cca2f0c066857508ba110c0ca83d508720f140a4838b071214ac17b8415081a164c2188587076605bc2b44149825a212a082c6d308ce0e744ba40c3819a0a5c244857508ba0f941b68c450856227c129858b034600aa027c45d0b9e0b92012c023003211742e783730b95008e012806b0046052408280c302e218640278b91073a0eac0c0818b0dd604d20c5c057100106060a48105004600940358171009e0e7430f8617089e1b4c407417183ba35ec3db404f804a01ac0118149020a013c0ee87b6809f013c01140c382921bf401182bd06d200960118149001204d415581050a6609bc22287e0804705240828023004a365c2da87df0aea030c09bc2410fd1030e06b8149004600940358d970b6a1fdc1ce80c3026a134403980c908b604143dd84670cd2176409681db0f5904b62ba8133022616242d585a7049a137c0e5411382660adc09b824a818715d408287df01ae162c23386690bb216ac2d3824d04c6137c0cb87ac804b008c012808d9ade035a012c1490fea0e942228009026a0234082802301ae046c295811307fe035a011c1490046030c3ff812d02920092096c149020a1f9c22780d703fe04d403482cf01d6087440b40c381860ebc0118149020a04b4012c1ff004904b622e85cf068a0a042dc83791631037e3dc83290f81030e06b82b7075e008c0a4845d018607fc03480eb02b203c404e81f5179e06e40de842b0316092c1bc86c302f20c62061c023075e0da2011c44f029204140048c17026a008c3f387e1088a037c332866717222f0c1c387e2811b0c0c09687f48047002409a8149182e035c04682b7004620343ff858b088a046c0c0852b040e1b3c0e68000811b00240a480248047002409a8149182e)))) (q (q (ReplayFast.packedGroup 6 0x2de201fc02b18c21b3c01f80e30322021201fc6f718c21b3c6c1806e807b28a40678a6a805704d400b82b5018a03ac02f829d159e0b12004c6f70a6a00242b3808f19b62f1c01589af17b600f466d86f7026a01b4013824d01520ad45d481eb053a069c0c48283014a02ca015c06b06ee0ecc2178d8f017a074405f40098a7e002400783bf011e05d46568d0b00d60ddc5e3803d0b3600ac2dd8a5516822d545808ccb03d22bb201bccdb0dee013c007859b007e0ad4162803d057e0ad414180370386157c28385390252135a059c0b3021a1bdc21580eb19b6028e00789d4810b0ad45e7406f80d6019c15a8233026a005c09283bf010a01bc051819100ea04540b3815881470ad4119853f001208fc0418a2880df01ac04283bf00de093460980a280df01ac15a8125010a0efc033823301a22a040378c61139e32b46a940d180d602141df8a3d00ea028e29f8009154102164cb81050726036a009c013010a068412a80a3002e04d40128497030102160098085049a025c0cd813104be05240f78b9701c9025e04f8096802702140ae80d10146004a068c08502ba125c00b8162810b093406681a1033609a4132814703de016c068808505722e5c65e80e502c6056c17a84470ca2192c5d28575035604845ec417782ee294a0d5c5050b75069637b80b4801300246aa4131801204c20d1c009035504be004812e834300243f7419f8012191a0cdc0090f61065e00487c4832b002443c418b80121f620c0c00911b105c6004894682db00244a0416b801225fa0b4c00912050596004899082c700244c1415d80121ff20adc00912e105460048966829f0024445414d8012249a0a4c0090fc9051e004891e828b0024401413b8012225209cc009116904de00488a2825b0024460411f801222ea08ec009107d046e004883682270024414410b80122182084c00910b1041e0048868820b00244d6410380122692080c00912a903f6004885c81db002447a40e98012242a06fc00911f9037600488e681b700244d140d9801224b206bc0091319030e0048922817f002447640bd8012229a05dc017026902e60178d22816f01cc0a640b5813e0082013c009004e2362051c09f0009026601d8ac48043001400b8135004203646898cb48043005c09a809708ae10741118005196a02ec367802101d9025e00b8135000a125c04540958012349a046c1a1011a2d5c18e8b34811b0c846c2408b80122b4a034c0090ad5012e0048850806700244b381d511d90016002801719ee04d2002c017026a01a4019806b0142327422b841d18a61b1c1b38005002e04d41de830905160c04025828f069e05bc08440698012019c0508367002e04d4035830909f600241838097024a01ac05086c7016a32f422d8cb51222331c2b6803b007200bc208828b0b0e03a40b784b9023e053a00bc09f002d00d62c58c90802f005c19980d8802f01a437b808b00d2027c00b88c3006a079c467408b80d21bdc0ea8069002e027c01a81d9124101a600b8069013e0a6a034c017011a0f94157804f00d20ad45d8800908a6022c4964069802e01a2046c009173a112404f892d0b160abc045c5310b8a1aa42ed81d116ce144c445406983aa01a2042c0091a5901ee00481d5123d01a6004809f123d016e004805a80931b3c34d402780120122012c00903a2225200bc0270dee2fdc22c801703fa1a940508035054a009422981e709162412012c1fd11c623441b088e90af6114c2d484e1004a0cb446e40278012005c22980a11206122c47380690b92009a034c009002e114c05089030916239c2c58d550b7a2b6c35388d90bb209e200bc1d5002d008604b817508b201a41ba802f007201ac094832d01421bdc5fb827f01d2062460c839706f2089200bc01703fa008401ac4590142171c62981a90b6e321c2dc4021802e1bdc01a8bf70dee0cd405086f703b20082024c955041a253a00bc1d5002d007600484fa802f007400b402783fa028460486730b6e16e402f848900f6009c15a8012803b002400e80491b2e27ca024c0a10d9e0abc02482b50b92318406d82c6809300244bf81b512e10076004806b187a25c41068978802f00240fe83e5019a088459785cf0142025c6aa853f010a04a456d81ab0b36013c0818aed0b46178c114817500d2007405b823f18c228dc01c801716022dec0a88427061a0122042c009044214fc6aa85cf00d6019c1df823f15b606ac2cd804f146e02145b2404f80122872022c009027501062c5803f80fe000201ac06b0731009646f81b511c500864b981b51301004e0048a00802325e4004c01302020022005c03d057d002600482c90016004c07e80110f9a03dc3fb8135073a02643ef80210b6a01a42ba8035026d0086009800b01fa00443e6801b0fee0e7407b813505761fd422286cf040e03c414e8633046a358408d401b87b202ac107851c8023002c00980fd003600443fa401b8026002c07e806b03a2102a008c013001603f4168400b817a0ccc05e82ed026a028461e806b089e002c17983510629002600d801301fa004404c8041001207fc09a86fd00421f9c1a88817013a0b040ac80dd0415008600980fd00821bf40ff8135001201a4159802508ba008404e852300aa0b040718159007e166c2c58cdb007a01fc1e08d0b06ee16ec5f1857d0216) (ReplayFast.packedGroup 6 0x116467f8c1880a705ec140404583820114031807300ea014c1da8ced01de0d12029c009002501160e0804500c601d46924045809e016c186806300ea014c5e88045067a3062029c30d00a602c428f856880b70ed40274053821e014c02d8b0c80c70aec5f4804e80bf017c135826704b21fa202fc07f02bd01160508cab14060c5c581403f829e14cc09b401b809e02ac65e80188007001c363801b070a001c00d8003009e0ae436780f08007013c15c801501820324075812500ba017c094829d00062b3c60d804f0b7616dc28d856103ee02cc0b0803e806b110403280f88037001c02780c50d8e35a40558307048e0f6c178807900330c1c2ba809d002600d409a4007802a006c003801880670d3402280248033006c0278019006610fc1af82b9029500ce019845b079a05d2019c0150b6a122409a842b188a2d7418580628037013c00d80c5018205d200dc01b0a3e01a400c803301c201d4017806d0e6600942178d5080db013c15c8d3480af363c0124033900a013a00dc5b5009e015c62d80328033006400d813100d601ba00dc0fb0032006c04e804f197a04d4229858b002214c42e286a90bb60744307813700d6056a00dc0dd01f6062a00cc01501ee0aec09a806901f6051c00e801b009e04dc15180190a3e146c10386cf17c20a7407880c7046a046200cc5bb0aea0062034c0690261005602781ef002a03fc0368c7f01dd01b600a81bb16d209b400e89ff040d005615c81ef002a08540d5401596d20ae400a80f100be03aa00acd3d0029018616f8024806b114c01a405b86420c5c5884033819213440b9823b09610066132858b08a60062012c009004a054401980b50fe6016c09a8459047a10b403080a5017a1ae448a4061804a09240a8405b804a00cc02d802503a203dc46e405b80d62262019c025001225840198963004a083446e4033822200940048150804b018415e8033016a0a7c15081e700b60444012405b80b600cc62985c711021ef41348d7080c30aac02d80330222092405e80ad0402163430c8001172216fc030826105a9018608880cb08b21b3c036869b00c2101a02dc03302220af405a805b01f61f3c0e887bc80b701ac06d4033857a00cc15582bd00b600840478145025e0a7c2ad8619172214cc04f816508b6035c04a8bbd08aa032426880bf0b8204fc20185891999027e12682bd013e030c010828705020a7c06885331af6059430c8b910572032406b845505f62ef4015852b017e16240998688813f016c04f80d081b703ec098403381a2005c01484970065034607d81448197314c16a40bd817a002449b40bd82e207744478c5303ce2522056c59b128a0002027c0ad009e00140988d9700d30574005c1dd00d6065a002c0ad00d2027c002809f004217241ad800b0595025606b8151043e05c2034c0ad191a02d2027c009015a013c04a808b01960214128804b017a03ec0ee8069043e04e205ec1ed04a2032c09480cd00221ae422a8029017a01d4156858d0502170409580b28197016c05280fb02d603dc6208028810b051c0ee814e809f013c00d807b00b601ac07d807181520212027c04f01f601ac0ad801b0151013e0fe83d9019a068c027801b1b06029c1ef817e809f004c066828100e2013c2cd8be3163d01c622d807116ba03ca04ac16d03ba04ea025c095009502f622d8dc2816706143408186815b002400e404d809a0152054c011041a0372050cb05161a0c4c503409d85560abc06e408f828a030c12e815080f701ec14d408582b60754076407f84d2096a029c3171629011602283370dc21552022c337008a0c741878a20808b286418b8b28806f00dc0048972806f00dc06d811703ba22ba01bc1d511ed00ae15581f2804f327c1de402592d223ba005cd970b92009400580a103890096012811b03a2044a012c1d30089002e2db800d014e18e400b847108ae04d2004c1ff0dee04d400b800b001201bc15a800b026a005c0158025135e345c22480a90dee014c01b80270301014e15a800b026a005c0158025135e345c22480a90dee04042c886b9052a036435380a5177e2e8c0814037801200ac09a86f70a62074409d86b902a6053c0528052804b1bdc09a801700160024037802b006e00940c0406f831607440cb4037806e04d405682b501ea112400486f70b221ae414a86a7177e2e8c02980a503a2053a029c1d1023d00de09a80ad056a03d4224800b0dee009e2c886b9052a0a6c35380a5177e2e8c0b44009826a005c0358131001600ac37b800906ae068c027859b004e02b404189e08013003c0158067026a005c00586f7047e30840d1804f0b36002403f400b806e06440428159024a038c0054037805604d400b86f70a6a00dc6b28cdb02ee060c0be8c6102b20b4c03a86cf0346013c2cd80850856014c1b182eb16420c3457d8b7b15ce2dbc59d84c50a9a1d7a01bc02b026a005c01b80a5013605644d780b2806f04d400b802b18421bdc01b842b0346013c2cd8270806f00ac09a8017013a056401b80ca80570b24015403f821203f4106811a80571bdc01f806b005601bc07481d1025901be37b803f00d600ac0f081d9032900ae01f806b0056318415a8135002e1bdc16980e319fa359404281f5013606e4590824b02463084215817902ae042c083811d01fa15ec18c852d0b62)) (q (ReplayFast.packedGroup 6 0xc0934007809e026c092806703be0cac003830101720064038401780de00c2005c5b7003e002c02d80571a42005c10b802b0686063a006c035019a007455e800d01260d9c184802c806b01bc03580308017004402b40038006002a009c003002500ce00180648047000c011403180060e62015c02b009900be001802b17e500b60158440804f000c29f4025805600bc01880f28023000c008401d800a029a00cc03505fd005e002842c802300d400840158006010a008c0190012012c00e80050042011400d80d500de00540198077004a00440288023019e017400b8a22804b05541fc401d880201ca00cc02700b5005e0468a1a802b00dc03a80248017162c16b4003805a000c02d4007877a000e00c8017003a04c4023801d0032005c00f80090042000c02b8567000e0124003802b057232f407a80af045e005418281888007002c00b801900420024015801d001e01cc6dc80f50006360c14c82b9024a00e402a8281014e0d1402289d90052166c02c4055803e005c00c80211822158c68e400b802e0064010800900a6015415c805f0036002c21680a505020d14508400b8656002a02fc0550572005c00c80210012007c00e80570ace001c024c2810ba608442488014800f063c003818c80430b0c51d8052802f005c01080b4806f018c0364013806e017c004804903ba22dc0ea801311fd017e00481e7009100de1c98036804b009402f806080b328141f68a0e80230044530805913bd0046008809d0142297a008c01113b5017e012807f00bd018e031808d0142279a03ac4cf072d01ce02980f500761b5c15d8c5907f501c602582fc806f0e7c01b4049809200dc1cf896a80930e9c1c9897a800701240014017802e000a037c111000501a6124800280b706a40014057947e000a02acbe90005014e34d8002809f3064001404d9852000a025c4570005011620b8002807f108400140358836000a016c5c7000500ae22c800280431734001401d876a000a00dc46d000500561a780568027045c0014011811a2772001c003009d002e1b783f8800f17bc18280568007002400f800b00260ae4010801b011604cc00180fb03ba00b414f81390052115417d80c9005614ac2c486888007006c04580150572000c1e4845b0192134401a807500a9000e00d808b003a007c008800b0006011c066802900de06640298007143d000e010800b0026005400180fb03ba0754016802908b603240df8589053e00ac22a80df015604e2010c015014a0084042402d83ba002c07d8015014a14cc01f8021815601ea003c007002a28ec01680708007007c00580cd003a00540038003009a01c4039802c8007007400580cd000e000c00f84ef0032005402d8033083201c40038015057202ac01680991991002e00580c102b9002e00a80a50042002c098401580120074004804f002a01a404b800700960114055808480d301a404b8015000e029c0ad8091001a14740544069812e01e407d806880f302cc027407782de1a8a000c0bd0001007e004801e80cb02b4032406f817610ba036c06d15150176514805d166101b64f48095152d0196058803680c7279404e8a8880c3279404f89ec80bf0284547405d812a02845a34059812a2992012c02513d1010e004813100d6010a028c193068e1ffa025c0d907260532022c045053500660048018808b036432f814c80330edc1d9878b008a32f402580190115012e15c80ab199101161db804e808701bc1c68230803f007c0218249033d010e00f80430156012a021c079003f011400f804f076e018200fc01f033e012c0c8813d008602d4275806c808702d400f804b033e09f415d81f101c5007e05a804300a202d41428043005e007c01480b500be019200fc01f0089010e05a804500ba106c03b828500860164007806280ef011402e841b08ae02d4098822d00ed017605a828500b901de03b81e303ca1ffa02ec059005202d402f805c80ef06743d9406d80be01640418a8080cb166c2c58a4501022c5a02ec59b0b162c5a02cc005010e022402f89e2808b001402c806d008a04c4023805d00ca001414240658106278a02ec005050a02dc02e8061817e045c032405d80da00140228131008e01644f1807d13a21b3c05b845900b201b400280450262011c4f1807d13a2017408b81431a2e01dc4fe8299007606b45028a03011e282c2ae8563048628340528060816f01141dd4083810602245034045808a01ac05f404580d60114687406d800a017a02cc00500b1010e02189cf00fa02244e94043808601b2030c1b3016e018446f81e31061030656d80b4804b2a7c0128a8a816f02dc0ea81e3106500160d2800480cb0ce403240bf85b2078c0f281db114902f653780cf1461005e00b8c350269019605e806503b220ba05ec06510a502de47181d3109902ce65e80e6804b0c7c01240b187420092056c3ad0049028618e8024813f0c6c012409d862e009204ac3130049023e1888024811b0c3c012407f8642009203cc0b706b9018e0318b12804703ec0114047808e0092037c38d0ffd01b604189ce80cb078c0f281d311d1018e0698a2480b702341a9802480a70be40124045808a00940d8804e808b0aec1868045009e0ed4676805b0502018c02980a50859014e0278045076a33b415d805b00a5018e109804e80b7) (q (ReplayFast.packedGroup 2 0x6c39d40038002033401f80a500d20d14140814100de166c0138b1f00062c72000c035001a01a4037800b0136005c09280250002004400d80290b36001c007803b005e004c12b80230079001e2cd8029004a0102000c0350d8e0034034801701360494012806f000e00a4051859b004a014c01780010076) (ReplayFast.packedGroup 0 0x1400a8009006a000c01980470002033401080a500d20d141408a071412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20332 : (runProg 6 (evenMask 217) (s20332,get4 s20332 0) p20332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h60 h63 h64 h78 h79 h80 h88 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s20332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5013 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1329,Z6812,Z1329,Z1329⟩,Z2224,Z3498⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5433,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1462 u124 124),(R Z7436 u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2507 113),Z3816⟩,⟨⟨(R u8 Z797 8),Z5566,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1800,Z7628,Z1800,Z1800⟩,(R u113 Z2708 113),Z4378⟩,⟨⟨Z1031,Z5734,Z1031,Z1031⟩,⟨Z1984,Z7844,Z1984,Z1984⟩,(R u126 Z2989 126),Z4608⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5314,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1377,Z6850,Z1377,Z1377⟩,Z2279,Z3619⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z5458,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨(R u29 Z1502 29),(R Z7464 u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2529 49),Z3880⟩,⟨⟨Z927,Z5604,Z927,Z927⟩,⟨Z1837,Z7725,Z1837,Z1837⟩,(R u126 Z2775 126),Z4443⟩,⟨⟨(R u24 Z1106 24),Z5803,(R u24 Z1106 24),(R u24 Z1106 24)⟩,(R u8 Z2043 8),(R u60 Z3054 60),Z4680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5348,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1407,(R Z7080 u80 80),Z1407,Z1407⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3675⟩,⟨⟨(R u79 Z550 79),Z5499,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1629 u64 64),(R (R Z7488 u64 64) u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2579 49),Z4087⟩,⟨⟨Z981,Z5658,Z981,Z981⟩,⟨Z1860,Z7764,Z1860,Z1860⟩,(R (R Z2838 u103 103) u127 127),Z4498⟩,⟨⟨Z1193,(R Z6341 u80 80),Z1193,Z1193⟩,(R (R Z2081 u72 72) u103 103),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4959⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5398,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1427,Z7354,Z1427,Z1427⟩,(R Z2457 u44 44),Z3738⟩,⟨⟨Z600,(R Z5534 u103 103),Z600,Z600⟩,⟨Z1725,Z7544,Z1725,Z1725⟩,(R u60 Z2645 60),Z4296⟩,⟨⟨(R u24 Z1000 24),Z5708,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1920 u103 103),(R Z7807 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2877,Z4538⟩,⟨⟨(R u24 (R u8 Z1217 8) 24),Z6777,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,(R u74 Z2182 74),Z3352,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5022,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u74 Z1336 74),(R Z6832 u44 44),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2232,Z3506⟩,⟨⟨(R u24 (R u8 Z373 8) 24),Z5437,(R u24 (R u8 Z373 8) 24),(R u24 (R u8 Z373 8) 24)⟩,⟨(R u29 Z1468 29),(R Z7444 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2512 113),Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5573,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,Z7691,Z1815,Z1815⟩,(R Z2731 u125 125),Z4403⟩,⟨⟨(R Z1038 u88 88),(R Z5753 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1999,Z2999,(R Z4631 u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5322,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1388,Z6859,Z1388,Z1388⟩,Z2290,Z3635⟩,⟨⟨Z512,Z5469,Z512,Z512⟩,⟨(R u29 Z1555 29),(R (R Z7468 u44 44) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2549 113),Z3884⟩,⟨⟨(R Z934 u66 66),Z5621,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1848,Z7735,Z1848,Z1848⟩,Z2783,Z4451⟩,⟨⟨(R u70 Z1131 70),(R Z5823 u103 103),(R u70 Z1131 70),(R u70 Z1131 70)⟩,Z2047,(R (R u60 Z3074 60) u64 64),Z4939⟩⟩,⟨⟨⟨Z165,Z5364,Z165,Z165⟩,⟨Z1411,(R Z7145 u44 44),Z1411,Z1411⟩,Z2382,Z3707⟩,⟨⟨(R u79 Z557 79),Z5514,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z7495,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,(R u49 Z2591 49),Z4095⟩,⟨⟨Z988,Z5668,Z988,Z988⟩,⟨Z1865,(R Z7775 u64 64),Z1865,Z1865⟩,(R u24 Z2844 24),Z4520⟩,⟨⟨(R Z1198 u88 88),(R Z6565 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2110 109),(R u126 Z3305 126),Z4966⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z5408,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u60 Z1432 60),(R Z7370 u44 44),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R Z2461 u44 44) u64 64),Z3760⟩,⟨⟨(R u74 Z607 74),Z5538,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1749,(R (R Z7551 u44 44) u64 64),Z1749,Z1749⟩,Z2661,Z4324⟩,⟨⟨Z1004,Z5713,Z1004,Z1004⟩,⟨Z1945,(R Z7817 u64 64),Z1945,Z1945⟩,(R Z2889 u88 88),(R Z4559 u103 103)⟩,⟨⟨(R u24 Z1223 24),(R Z6785 u80 80),(R u24 Z1223 24),(R u24 Z1223 24)⟩,Z2204,Z3366,Z4991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5030 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u74 Z1347 74),(R Z6838 u64 64),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2239,Z3564⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5447,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u29 Z1475 29),(R Z7449 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2518 113),Z3858⟩,⟨⟨Z883,Z5593,Z883,Z883⟩,⟨Z1821,Z7699,Z1821,Z1821⟩,Z2757,Z4424⟩,⟨⟨(R u93 Z1070 93),Z5774,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2032,(R u63 Z3018 63),Z4651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5331,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1395,(R Z6867 u44 44),Z1395,Z1395⟩,(R Z2294 u124 124),Z3644⟩,⟨⟨Z536,(R Z5481 u103 103),Z536,Z536⟩,⟨(R u93 Z1580 93),(R (R (R Z7473 u44 44) u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2553 113),Z4068⟩,⟨⟨Z960,Z5634,Z960,Z960⟩,⟨Z1852,Z7744,Z1852,Z1852⟩,(R u63 Z2807 63),Z4471⟩,⟨⟨(R u24 Z1154 24),Z5853,(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2067,(R u126 Z3195 126),Z4947⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z5368,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1416,(R Z7156 u44 44),Z1416,Z1416⟩,(R u45 Z2393 45),Z3718⟩,⟨⟨Z571,Z5521,Z571,Z571⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7524 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2605 113),Z4103⟩,⟨⟨Z992,Z5676,Z992,Z992⟩,⟨Z1869,(R (R Z7781 u44 44) u64 64),Z1869,Z1869⟩,(R u24 Z2853 24),Z4526⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),Z6737,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,Z2144,Z3318,Z4970⟩⟩,⟨⟨⟨(R u8 Z310 8),Z5422,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1442,Z7390,Z1442,Z1442⟩,(R (R Z2484 u80 80) u110 110),Z3764⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z5551 u103 103),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1761 u66 66),(R Z7590 u44 44),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R Z2675 u124 124),Z4332⟩,⟨⟨Z1009,Z5720,Z1009,Z1009⟩,⟨(R u70 Z1957 70),(R (R Z7822 u44 44) u64 64),(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R u113 Z2933 113),Z4576⟩,⟨⟨(R u93 Z1286 93),(R Z6791 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2211 u44 44),Z3434,Z4998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5042,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1355 u94 94),Z6842,(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2270,Z3614⟩,⟨⟨(R u74 Z488 74),Z5454,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u93 Z1490 93),(R (R Z7454 u44 44) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2524 49),Z3863⟩,⟨⟨Z907,(R Z5600 u103 103),Z907,Z907⟩,⟨Z1828,(R Z7711 u64 64),Z1828,Z1828⟩,Z2770,Z4431⟩,⟨⟨(R u93 Z1083 93),(R Z5792 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u8 Z2037 8),(R (R Z3047 u124 124) u127 127),Z4660⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5336,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1402,(R Z7071 u80 80),Z1402,Z1402⟩,(R u45 Z2306 45),Z3656⟩,⟨⟨(R u79 Z544 79),Z5488,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z7481 u80 80),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u113 Z2557 113),Z4078⟩,⟨⟨Z970,Z5654,Z970,Z970⟩,⟨Z1856,(R Z7750 u44 44),Z1856,Z1856⟩,(R (R Z2834 u103 103) u127 127),Z4491⟩,⟨⟨Z1186,(R Z6309 u80 80),Z1186,Z1186⟩,(R Z2077 u103 103),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z4954⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z5385,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R u60 Z1422 60),(R (R Z7300 u44 44) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 (R u79 Z2412 79) 109),Z3724⟩,⟨⟨(R u74 Z593 74),Z5527,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7540,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2615 113),Z4256⟩,⟨⟨(R u24 Z996 24),Z5689,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z1879 45),(R Z7798 u44 44),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2869,Z4532⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),Z6768,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,(R (R Z2162 u10 10) u44 44),Z3333,Z4974⟩⟩,⟨⟨⟨(R u8 Z358 8),Z5426,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1451,(R Z7409 u80 80),Z1451,Z1451⟩,(R u49 Z2494 49),Z3799⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z5559 u103 103),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1770,(R Z7612 u44 44),Z1770,Z1770⟩,(R Z2679 u124 124),Z4355⟩,⟨⟨Z1024,(R Z5727 u103 103),Z1024,Z1024⟩,⟨(R u70 Z1966 70),(R Z7827 u44 44),(R u70 Z1966 70),(R u70 Z1966 70)⟩,(R u60 Z2961 60),Z4596⟩,⟨⟨(R u93 Z1299 93),(R Z6799 u44 44),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2219,Z3489,Z5005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5016,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1330 u10 10),Z6829,(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2225,Z3500⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z5434,(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨(R Z1463 u124 124),(R (R Z7437 u44 44) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u113 Z2508 113),Z3817⟩,⟨⟨(R (R Z800 u14 14) u15 15),Z5567,(R (R Z800 u14 14) u15 15),(R (R Z800 u14 14) u15 15)⟩,⟨(R Z1812 u103 103),Z7688,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2713 113),Z4379⟩,⟨⟨Z1035,Z5738,Z1035,Z1035⟩,⟨Z1989,Z7846,Z1989,Z1989⟩,(R u126 Z2990 126),(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5316,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1380,Z6852,Z1380,Z1380⟩,Z2281,Z3620⟩,⟨⟨(R u74 Z501 74),Z5459,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u29 Z1505 29),(R Z7465 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2530 49),Z3881⟩,⟨⟨(R Z930 u66 66),Z5612,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1840 u44 44),Z7730,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u126 Z2777 126),Z4444⟩,⟨⟨(R u24 Z1108 24),Z5807,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2044,(R u60 Z3061 60),Z4694⟩⟩,⟨⟨⟨Z141,Z5352,Z141,Z141⟩,⟨Z1408,Z7087,Z1408,Z1408⟩,(R u45 Z2330 45),Z3680⟩,⟨⟨(R u79 Z551 79),Z5510,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1639,Z7490,Z1639,Z1639⟩,(R u49 Z2587 49),Z4088⟩,⟨⟨Z983,Z5659,Z983,Z983⟩,⟨Z1861,(R Z7769 u44 44),Z1861,Z1861⟩,(R (R Z2839 u103 103) u127 127),Z4500⟩,⟨⟨(R Z1195 u88 88),Z6533,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2082 u72 72),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4960⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5399,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u60 Z1428 60),(R Z7355 u44 44),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R Z2458 u44 44) u64 64),Z3756⟩,⟨⟨Z601,Z5535,Z601,Z601⟩,⟨Z1735,(R Z7545 u64 64),Z1735,Z1735⟩,(R u60 Z2646 60),Z4314⟩,⟨⟨(R u24 Z1001 24),(R Z5709 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1924,Z7810,Z1924,Z1924⟩,Z2878,Z4539⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),(R Z6782 u80 80),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,(R Z2183 u110 110),Z3353,(R Z4983 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5024,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1337,Z6833,Z1337,Z1337⟩,Z2235,Z3528⟩,⟨⟨(R u8 (R Z375 u6 6) 8),Z5438,(R u8 (R Z375 u6 6) 8),(R u8 (R Z375 u6 6) 8)⟩,⟨(R u29 Z1471 29),(R Z7445 u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2513 113),Z3825⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5577,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),(R Z7696 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2734,Z4404⟩,⟨⟨Z1039,Z5754,Z1039,Z1039⟩,Z2001,(R u63 (R u60 Z3005 60) 63),(R Z4632 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5323,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1389,Z6861,Z1389,Z1389⟩,(R Z2291 u124 124),Z3639⟩,⟨⟨Z521,(R Z5473 u103 103),Z521,Z521⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7469 u44 44) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2550 113),Z3885⟩,⟨⟨Z936,(R Z5625 u103 103),Z936,Z936⟩,⟨Z1849,(R Z7740 u64 64),Z1849,Z1849⟩,Z2787,Z4452⟩,⟨⟨(R u70 Z1140 70),(R Z5824 u103 103),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u8 Z2048 8),(R (R u60 (R Z3075 u44 44) 60) u64 64),Z4940⟩⟩,⟨⟨⟨Z176,(R Z5365 u103 103),Z176,Z176⟩,⟨Z1412,Z7148,Z1412,Z1412⟩,(R u45 Z2383 45),Z3708⟩,⟨⟨Z562,Z5515,Z562,Z562⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z7514,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,(R u113 Z2602 113),Z4099⟩,⟨⟨Z989,(R Z5672 u103 103),Z989,Z989⟩,⟨Z1866,(R Z7776 u44 44),Z1866,Z1866⟩,Z2846,(R Z4522 u103 103)⟩,⟨⟨(R Z1199 u88 88),(R Z6573 u44 44),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2121 109),(R u126 Z3306 126),Z4967⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z5418,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u60 Z1433 60),Z7373,(R u60 Z1433 60),(R u60 Z1433 60)⟩,Z2469,Z3761⟩,⟨⟨Z611,(R Z5543 u103 103),Z611,Z611⟩,⟨Z1750,Z7559,Z1750,Z1750⟩,Z2664,Z4326⟩,⟨⟨Z1005,(R Z5717 u103 103),Z1005,Z1005⟩,⟨(R Z1946 u6 6),(R Z7818 u44 44),(R Z1946 u6 6),(R Z1946 u6 6)⟩,(R u113 Z2921 113),Z4563⟩,⟨⟨Z1254,(R (R Z6786 u44 44) u80 80),Z1254,Z1254⟩,Z2207,Z3395,(R Z4994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5031 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1348,Z6839,Z1348,Z1348⟩,Z2240,Z3575⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5448,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u29 Z1478 29),(R Z7451 u80 80),(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u113 Z2521 113),Z3859⟩,⟨⟨Z894,Z5594,Z894,Z894⟩,⟨Z1822,(R Z7705 u44 44),Z1822,Z1822⟩,(R u126 Z2762 126),Z4426⟩,⟨⟨(R u93 Z1076 93),(R Z5789 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u8 Z2034 8),Z3041,Z4655⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5333,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1396,(R (R Z6868 u44 44) u64 64),Z1396,Z1396⟩,(R u45 Z2297 45),Z3647⟩,⟨⟨(R u79 Z539 79),(R Z5482 u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1581 93),(R Z7475 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2554 113),Z4071⟩,⟨⟨Z967,Z5638,Z967,Z967⟩,⟨Z1853,(R Z7747 u64 64),Z1853,Z1853⟩,Z2810,Z4472⟩,⟨⟨(R u24 Z1155 24),Z5989,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2068,(R u126 (R (R Z3205 u110 110) u125 125) 126),Z4948⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z5369,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R u60 Z1417 60),Z7165,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u63 (R u45 Z2394 45) 63),Z3719⟩,⟨⟨Z573,Z5522,Z573,Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2612 113),Z4104⟩,⟨⟨Z993,(R Z5680 u103 103),Z993,Z993⟩,⟨Z1870,Z7789,Z1870,Z1870⟩,(R u24 Z2859 24),Z4527⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),Z6740,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,(R (R Z2158 u10 10) u44 44),Z3319,(R Z4971 u103 103)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5423 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1444,(R Z7403 u80 80),Z1444,Z1444⟩,(R (R Z2485 u80 80) u110 110),Z3765⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5552,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R Z1762 u66 66),(R Z7598 u44 44),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R Z2676 u124 124),(R Z4339 u103 103)⟩,⟨⟨Z1018,Z5721,Z1018,Z1018⟩,⟨(R u70 Z1960 70),(R Z7823 u44 44),(R u70 Z1960 70),(R u70 Z1960 70)⟩,(R u113 Z2934 113),(R Z4591 u103 103)⟩,⟨⟨(R u93 Z1287 93),Z6793,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2212 u44 44),Z3439,Z5002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5043,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,Z6844,Z1360,Z1360⟩,Z2273,Z3615⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z5455,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,⟨(R u93 Z1493 93),(R Z7459 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2525 49),Z3866⟩,⟨⟨Z908,Z5601,Z908,Z908⟩,⟨Z1830,(R Z7712 u44 44),Z1830,Z1830⟩,(R u126 Z2771 126),Z4435⟩,⟨⟨Z1091,Z5796,Z1091,Z1091⟩,Z2038,(R (R Z3048 u124 124) u127 127),Z4675⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5341,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1403,(R Z7073 u80 80),Z1403,Z1403⟩,(R (R u45 Z2312 45) u61 61),Z3671⟩,⟨⟨(R u79 Z545 79),Z5489,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z7484 u80 80),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2558 113),Z4079⟩,⟨⟨Z971,(R Z5655 u103 103),Z971,Z971⟩,⟨Z1857,(R Z7752 u44 44),Z1857,Z1857⟩,(R Z2835 u127 127),Z4492⟩,⟨⟨Z1187,(R Z6313 u80 80),Z1187,Z1187⟩,(R (R Z2078 u72 72) u103 103),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z4955⟩⟩,⟨⟨⟨(R Z218 u6 6),Z5386,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u60 Z1423 60),(R Z7305 u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 (R u79 Z2421 79) 109),Z3733⟩,⟨⟨(R u74 Z594 74),Z5528,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7541,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2616 113),Z4264⟩,⟨⟨Z997,Z5693,Z997,Z997⟩,⟨(R u45 Z1886 45),(R Z7799 u44 44),(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2871,Z4534⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),Z6769,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,Z2176,Z3335,Z4975⟩⟩,⟨⟨⟨(R u24 (R u8 Z359 8) 24),Z5427,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1456,(R Z7412 u80 80),Z1456,Z1456⟩,(R u49 Z2495 49),Z3800⟩,⟨⟨(R u8 Z794 8),(R Z5560 u103 103),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1788,(R Z7616 u44 44),Z1788,Z1788⟩,(R Z2680 u124 124),Z4356⟩,⟨⟨Z1025,(R Z5728 u103 103),Z1025,Z1025⟩,⟨(R u70 Z1969 70),(R Z7828 u44 44),(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u60 Z2962 60),Z4599⟩,⟨⟨Z1304,Z6800,Z1304,Z1304⟩,Z2220,Z3491,Z5006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5017,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1333 u10 10),Z6830,(R Z1333 u10 10),(R Z1333 u10 10)⟩,Z2229,Z3501⟩,⟨⟨(R u8 Z371 8),(R Z5435 u103 103),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R Z1464 u124 124),(R Z7442 u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2509 113),Z3820⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5568,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),Z7689,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2714 113),Z4395⟩,⟨⟨(R Z1036 u88 88),Z5739,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1996,(R Z7848 u64 64),Z1996,Z1996⟩,(R u126 Z2991 126),(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5320,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1382,(R Z6856 u44 44),Z1382,Z1382⟩,Z2286,Z3632⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z5460,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,⟨Z1553,(R Z7466 u80 80),Z1553,Z1553⟩,(R u49 Z2531 49),Z3882⟩,⟨⟨(R Z932 u66 66),Z5619,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1845,Z7733,Z1845,Z1845⟩,(R u126 Z2778 126),Z4447⟩,⟨⟨(R Z1120 u6 6),(R Z5818 u103 103),(R Z1120 u6 6),(R Z1120 u6 6)⟩,(R u8 Z2045 8),(R u60 Z3067 60),Z4695⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5353,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1409,Z7126,Z1409,Z1409⟩,(R u45 Z2331 45),Z3684⟩,⟨⟨(R u79 Z555 79),Z5512,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z7493,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,(R u49 Z2588 49),(R Z4091 u103 103)⟩,⟨⟨Z985,Z5666,Z985,Z985⟩,⟨Z1862,Z7770,Z1862,Z1862⟩,Z2840,Z4515⟩,⟨⟨(R Z1196 u88 88),Z6537,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2083,(R u63 (R Z3237 u61 61) 63),Z4961⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5403,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u60 Z1429 60),Z7362,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R Z2459 u64 64),Z3758⟩,⟨⟨(R u74 Z605 74),Z5536,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1736,(R Z7546 u44 44),Z1736,Z1736⟩,Z2651,Z4316⟩,⟨⟨(R u24 Z1002 24),Z5711,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1930,Z7813,Z1930,Z1930⟩,Z2880,Z4540⟩,⟨⟨(R u24 (R u8 Z1220 8) 24),(R Z6783 u80 80),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,Z2189,Z3357,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5025,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u74 Z1341 74),Z6835,(R u74 Z1341 74),(R u74 Z1341 74)⟩,Z2237,Z3546⟩,⟨⟨Z406,Z5439,Z406,Z406⟩,⟨(R u29 Z1473 29),(R (R Z7446 u44 44) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2515 113),Z3830⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5587,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z7697,Z1818,Z1818⟩,(R Z2755 u62 62),Z4406⟩,⟨⟨(R Z1040 u88 88),(R Z5763 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2003,(R u63 (R u60 Z3006 60) 63),(R Z4635 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5328,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1391,(R Z6862 u64 64),Z1391,Z1391⟩,(R Z2292 u124 124),Z3641⟩,⟨⟨Z522,Z5474,Z522,Z522⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7470 u44 44) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2551 113),Z3886⟩,⟨⟨Z957,(R Z5627 u103 103),Z957,Z957⟩,⟨Z1850,(R Z7741 u44 44),Z1850,Z1850⟩,(R u63 Z2795 63),Z4455⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R Z5828 u103 103),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u8 Z2049 8),(R (R u60 (R Z3077 u44 44) 60) u64 64),Z4941⟩⟩,⟨⟨⟨Z177,Z5366,Z177,Z177⟩,⟨Z1413,Z7150,Z1413,Z1413⟩,(R u45 Z2384 45),Z3710⟩,⟨⟨Z565,Z5516,Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7516,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2603 113),Z4100⟩,⟨⟨(R u24 Z990 24),Z5674,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1867,(R Z7777 u44 44),Z1867,Z1867⟩,(R u24 Z2847 24),(R Z4523 u103 103)⟩,⟨⟨Z1200,Z6613,Z1200,Z1200⟩,(R u109 Z2122 109),Z3310,Z4968⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u66 66) 70) u72 72),Z5419,(R (R u70 (R Z296 u66 66) 70) u72 72),(R (R u70 (R Z296 u66 66) 70) u72 72)⟩,⟨Z1440,(R Z7379 u44 44),Z1440,Z1440⟩,Z2478,Z3762⟩,⟨⟨(R Z616 u80 80),Z5546,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1759,Z7562,Z1759,Z1759⟩,Z2667,Z4327⟩,⟨⟨(R u24 Z1007 24),Z5718,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1948 u6 6),(R Z7819 u44 44),(R Z1948 u6 6),(R Z1948 u6 6)⟩,(R u113 Z2927 113),Z4567⟩,⟨⟨(R u29 Z1255 29),(R Z6787 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2209,Z3399,Z4996⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z5032 u103 103),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u74 Z1349 74),Z6840,(R u74 Z1349 74),(R u74 Z1349 74)⟩,Z2241,Z3594⟩,⟨⟨(R u65 Z446 65),Z5449,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7452 u64 64) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2522,Z3860⟩,⟨⟨Z905,Z5598,Z905,Z905⟩,⟨Z1824,Z7706,Z1824,Z1824⟩,(R u126 Z2768 126),Z4427⟩,⟨⟨(R u93 Z1077 93),(R Z5790 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2035,Z3045,Z4656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5334,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1400,Z6876,Z1400,Z1400⟩,(R u45 Z2298 45),Z3649⟩,⟨⟨Z542,(R Z5483 u103 103),Z542,Z542⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z7477 u80 80),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u113 Z2555 113),Z4072⟩,⟨⟨Z968,Z5643,Z968,Z968⟩,⟨Z1854,(R Z7748 u44 44),Z1854,Z1854⟩,Z2817,(R Z4484 u103 103)⟩,⟨⟨(R u24 Z1158 24),Z5993,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2070,(R u126 (R (R Z3206 u94 94) u125 125) 126),Z4952⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z5375,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u60 Z1420 60),Z7168,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u63 (R u45 Z2396 45) 63),Z3721⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5525,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7532 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2613 113),Z4107⟩,⟨⟨(R u24 Z994 24),(R Z5682 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1871,Z7792,Z1871,Z1871⟩,Z2867,Z4528⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),(R Z6741 u44 44),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,(R (R Z2159 u10 10) u44 44),Z3320,Z4972⟩⟩,⟨⟨⟨(R u79 Z343 79),Z5424,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1445,(R (R Z7404 u44 44) u80 80),Z1445,Z1445⟩,(R (R Z2487 u80 80) u110 110),Z3793⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5554,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R Z1763 u66 66),(R Z7605 u44 44),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2677,Z4343⟩,⟨⟨Z1019,(R Z5725 u103 103),Z1019,Z1019⟩,⟨Z1962,(R Z7825 u44 44),Z1962,Z1962⟩,Z2946,(R Z4592 u103 103)⟩,⟨⟨(R u93 Z1292 93),Z6795,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2217,Z3471,Z5003⟩⟩⟩,⟨⟨⟨⟨Z88,Z5047,Z88,Z88⟩,⟨Z1368,Z6848,Z1368,Z1368⟩,Z2275,Z3616⟩,⟨⟨(R u78 (R u74 Z492 74) 78),(R Z5456 u103 103),(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R Z7461 u44 44) u80 80),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R u49 Z2526 49),Z3868⟩,⟨⟨Z920,Z5602,Z920,Z920⟩,⟨Z1831,(R Z7714 u44 44),Z1831,Z1831⟩,Z2773,(R Z4439 u103 103)⟩,⟨⟨Z1095,Z5798,Z1095,Z1095⟩,(R u8 Z2039 8),(R Z3049 u124 124),Z4676⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5342,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1404,(R Z7074 u80 80),Z1404,Z1404⟩,(R u109 Z2318 109),Z3672⟩,⟨⟨Z546,Z5494,Z546,Z546⟩,⟨Z1606,(R (R Z7485 u64 64) u80 80),Z1606,Z1606⟩,(R u49 Z2576 49),Z4080⟩,⟨⟨Z979,Z5656,Z979,Z979⟩,⟨Z1858,(R (R Z7753 u44 44) u64 64),Z1858,Z1858⟩,(R Z2836 u103 103),Z4495⟩,⟨⟨Z1190,(R Z6317 u80 80),Z1190,Z1190⟩,(R (R Z2079 u72 72) u103 103),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4956⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5392 u103 103),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1425,Z7312,Z1425,Z1425⟩,Z2435,Z3735⟩,⟨⟨(R u74 Z595 74),Z5532,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1712,Z7542,Z1712,Z1712⟩,(R u113 Z2617 113),Z4268⟩,⟨⟨Z998,Z5694,Z998,Z998⟩,⟨(R u109 Z1905 109),(R Z7801 u44 44),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2872,Z4535⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),Z6770,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,(R u74 Z2177 74),Z3339,Z4979⟩⟩,⟨⟨⟨(R u24 (R u8 Z361 8) 24),Z5431,(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨Z1460,(R (R Z7416 u44 44) u80 80),Z1460,Z1460⟩,(R u49 Z2505 49),Z3811⟩,⟨⟨(R u8 Z795 8),(R Z5561 u103 103),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1789,(R (R Z7617 u44 44) u64 64),Z1789,Z1789⟩,Z2681,Z4372⟩,⟨⟨Z1029,Z5732,Z1029,Z1029⟩,⟨(R Z1971 u110 110),(R (R Z7829 u44 44) u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 Z2978 126),Z4603⟩,⟨⟨Z1307,Z6807,Z1307,Z1307⟩,Z2222,Z3495,Z5007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z5021 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1335,Z6831,Z1335,Z1335⟩,Z2231,Z3505⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5436,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1465 u124 124),(R (R Z7443 u64 64) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2511 113),Z3821⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),(R Z7690 u44 44),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2720 113),Z4400⟩,⟨⟨(R Z1037 u88 88),Z5743,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z1998,(R Z2996 u124 124),(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5321,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1383,Z6857,Z1383,Z1383⟩,(R Z2289 u124 124),Z3633⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5468,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u29 Z1554 29),(R (R Z7467 u64 64) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2532 49),Z3883⟩,⟨⟨(R Z933 u66 66),Z5620,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1846,(R Z7734 u44 44),Z1846,Z1846⟩,(R u126 Z2780 126),Z4448⟩,⟨⟨(R u70 Z1127 70),(R Z5819 u103 103),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u8 Z2046 8),(R (R u60 (R Z3073 u44 44) 60) u64 64),Z4696⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5355 u103 103),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1410,(R Z7130 u44 44),Z1410,Z1410⟩,(R u45 Z2334 45),Z3686⟩,⟨⟨(R u79 Z556 79),(R Z5513 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z7494 u44 44),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u49 Z2589 49),(R Z4092 u103 103)⟩,⟨⟨Z986,Z5667,Z986,Z986⟩,⟨Z1864,Z7772,Z1864,Z1864⟩,Z2841,Z4519⟩,⟨⟨(R Z1197 u88 88),(R Z6541 u44 44),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2084 45),(R u126 Z3304 126),Z4962⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z5404,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u60 Z1431 60),(R Z7363 u44 44),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R (R Z2460 u44 44) u64 64),Z3759⟩,⟨⟨(R u74 Z606 74),Z5537,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1737,(R Z7550 u44 44),Z1737,Z1737⟩,Z2660,Z4320⟩,⟨⟨Z1003,Z5712,Z1003,Z1003⟩,⟨Z1936,(R Z7814 u64 64),Z1936,Z1936⟩,Z2883,Z4555⟩,⟨⟨(R u24 (R u8 Z1221 8) 24),(R Z6784 u80 80),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,Z2203,Z3359,Z4987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5029 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u74 Z1343 74),Z6837,(R u74 Z1343 74),(R u74 Z1343 74)⟩,Z2238,Z3551⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5444,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u29 Z1474 29),(R Z7447 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2516 113),Z3854⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5589,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,(R Z7698 u44 44),Z1819,Z1819⟩,(R Z2756 u62 62),Z4407⟩,⟨⟨(R Z1041 u88 88),(R Z5764 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2030,(R u60 Z3009 60),(R Z4636 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5329,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1394,(R Z6863 u44 44),Z1394,Z1394⟩,(R Z2293 u124 124),Z3642⟩,⟨⟨Z528,Z5477,Z528,Z528⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7472 u44 44) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2552 113),Z4064⟩,⟨⟨Z959,(R Z5628 u103 103),Z959,Z959⟩,⟨Z1851,Z7742,Z1851,Z1851⟩,(R u63 Z2796 63),Z4470⟩,⟨⟨Z1148,Z5843,Z1148,Z1148⟩,(R u8 Z2050 8),(R (R u60 (R Z3078 u44 44) 60) u64 64),Z4945⟩⟩,⟨⟨⟨Z187,Z5367,Z187,Z187⟩,⟨Z1414,(R Z7152 u44 44),Z1414,Z1414⟩,(R u63 (R u45 Z2385 45) 63),Z3716⟩,⟨⟨Z570,Z5517,Z570,Z570⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7523,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2604 113),Z4102⟩,⟨⟨Z991,Z5675,Z991,Z991⟩,⟨Z1868,(R Z7778 u44 44),Z1868,Z1868⟩,(R u24 Z2850 24),(R Z4524 u103 103)⟩,⟨⟨(R u24 Z1203 24),(R Z6733 u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2136,(R (R Z3315 u124 124) u127 127),Z4969⟩⟩,⟨⟨⟨Z300,Z5420,Z300,Z300⟩,⟨Z1441,(R Z7381 u44 44),Z1441,Z1441⟩,(R (R Z2483 u80 80) u110 110),Z3763⟩,⟨⟨(R u79 Z767 79),Z5547,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R Z1760 u66 66),Z7582,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2673,Z4331⟩,⟨⟨(R u24 Z1008 24),Z5719,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u70 Z1954 70),(R Z7821 u44 44),(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R u113 Z2928 113),Z4575⟩,⟨⟨(R u93 Z1281 93),(R Z6789 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2210 u44 44),Z3427,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5038,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u74 Z1353 74),(R Z6841 u44 44),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2269,Z3613⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z5450,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u93 Z1489 93),(R Z7453 u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2523 49),Z3861⟩,⟨⟨Z906,Z5599,Z906,Z906⟩,⟨Z1825,Z7710,Z1825,Z1825⟩,(R u126 Z2769 126),Z4428⟩,⟨⟨(R u93 Z1082 93),(R Z5791 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2036,(R (R Z3046 u124 124) u127 127),Z4659⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5335,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1401,Z6879,Z1401,Z1401⟩,(R u45 Z2299 45),Z3651⟩,⟨⟨(R u79 Z543 79),(R Z5484 u103 103),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1590 93),(R Z7479 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2556 113),Z4076⟩,⟨⟨Z969,Z5653,Z969,Z969⟩,⟨Z1855,(R Z7749 u44 44),Z1855,Z1855⟩,Z2820,Z4487⟩,⟨⟨Z1167,(R Z6001 u44 44),Z1167,Z1167⟩,Z2073,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z4953⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5377,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1421,(R Z7299 u80 80),Z1421,Z1421⟩,(R u109 Z2409 109),Z3722⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z5526,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7539 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2614 113),Z4108⟩,⟨⟨(R u24 Z995 24),(R Z5683 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u45 Z1873 45),(R Z7797 u44 44),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2868,Z4531⟩,⟨⟨(R u24 Z1210 24),Z6746,(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R (R Z2160 u10 10) u44 44),Z3328,Z4973⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z5425,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1450,(R Z7407 u80 80),Z1450,Z1450⟩,(R u49 Z2490 49),Z3794⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z5555,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1765,(R Z7611 u64 64),Z1765,Z1765⟩,(R Z2678 u124 124),Z4352⟩,⟨⟨Z1023,(R Z5726 u103 103),Z1023,Z1023⟩,⟨(R u70 Z1963 70),(R (R Z7826 u44 44) u64 64),(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R u60 Z2950 60),Z4595⟩,⟨⟨(R u93 Z1293 93),Z6798,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2218,Z3488,(R Z5004 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5313,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1374,(R Z6849 u44 44),Z1374,Z1374⟩,Z2277,Z3618⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z5457,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R u29 Z1501 29),(R Z7462 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2528 49),Z3875⟩,⟨⟨Z922,Z5603,Z922,Z922⟩,⟨Z1834,(R Z7716 u44 44),Z1834,Z1834⟩,(R u126 Z2774 126),(R Z4440 u103 103)⟩,⟨⟨(R u24 Z1096 24),Z5802,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u8 Z2040 8),(R (R Z3050 u124 124) u127 127),Z4679⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5347,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1406,(R (R Z7075 u44 44) u80 80),Z1406,Z1406⟩,(R u109 Z2319 109),Z3674⟩,⟨⟨Z547,Z5495,Z547,Z547⟩,⟨(R u24 Z1623 24),(R Z7486 u80 80),(R u24 Z1623 24),(R u24 Z1623 24)⟩,(R u49 Z2578 49),Z4083⟩,⟨⟨Z980,Z5657,Z980,Z980⟩,⟨Z1859,Z7761,Z1859,Z1859⟩,(R (R Z2837 u103 103) u127 127),Z4496⟩,⟨⟨Z1192,(R (R Z6321 u44 44) u80 80),Z1192,Z1192⟩,(R (R Z2080 u72 72) u103 103),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4958 u103 103)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5393 u103 103),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u60 Z1426 60),Z7353,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2456 u44 44) u64 64),Z3737⟩,⟨⟨Z599,Z5533,Z599,Z599⟩,⟨Z1723,Z7543,Z1723,Z1723⟩,Z2628,Z4295⟩,⟨⟨Z999,Z5698,Z999,Z999⟩,⟨(R u109 Z1906 109),(R (R Z7802 u44 44) u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2874,Z4536⟩,⟨⟨(R u24 Z1216 24),Z6771,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u74 Z2178 74),Z3351,Z4980⟩⟩,⟨⟨⟨(R u8 Z362 8),Z5432,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R Z1461 u124 124),(R Z7421 u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u113 Z2506 113),Z3813⟩,⟨⟨Z796,(R Z5562 u103 103),Z796,Z796⟩,⟨Z1799,Z7625,Z1799,Z1799⟩,(R u49 Z2682 49),Z4377⟩,⟨⟨Z1030,Z5733,Z1030,Z1030⟩,⟨Z1983,Z7835,Z1983,Z1983⟩,(R u126 Z2979 126),Z4607⟩,⟨⟨Z1322,(R Z6811 u44 44),Z1322,Z1322⟩,Z2223,Z3496,Z5008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20332 ok20332)
