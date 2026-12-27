import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s38717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 1153052355618258952) (lf 57349)) (node (lf 85837127663781805736280084) (lf 900812289283219496) (lf 9076870049835984470086) (lf 85837127663781805736280084)) (node (lf 31339772813353) (lf 92369580261406) (lf 31339772813353) (lf 31339772813353)) (node (lf 16577650887) (lf 1130517865075179532) (lf 16577650887) (lf 16577650887))) (node (node (lf 1122313) (lf 3375405) (lf 1153051256509267982) (lf 1122313)) (node (lf 100617059377319) (lf 963875879145463872) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389140541) (lf 9298023796645367906344) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490641) (lf 1071941933532561430) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 10671480967) (lf 3408225) (lf 1044926379994693664) (lf 10671480967)) (node (lf 11068532865973856059404) (lf 86871619387416) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15369609413) (lf 109962840309806) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 140748629696550) (lf 16040911047) (lf 16040911047))) (node (node (lf 84022336846697872777953286) (lf 963853888912908312) (lf 8560226089090658467876) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 6641539521041959993372) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510062301381) (lf 9298122889031309770816) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727329415221) (lf 1130538762238869612) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1597579) (lf 3227913) (lf 1107962482066194444) (lf 1597579)) (node (lf 999886538786652302) (lf 918828892922937388) (lf 9076870070726705397868) (lf 999886538786652302)) (node (lf 4362543145) (lf 7527082316872943042590) (lf 4362543145) (lf 4362543145)) (node (lf 761939) (lf 1130511268139532302) (lf 761939) (lf 761939))) (node (node (lf 13490135177) (lf 3359035) (lf 6789149498030877360148) (lf 13490135177)) (node (lf 31338833174537) (lf 1135017065582231619) (lf 31338833174537) (lf 31338833174537)) (node (lf 16980091037) (lf 6715398563727063498796) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 138002668584992) (lf 1876163) (lf 1876163))) (node (node (lf 3422724115) (lf 3244397) (lf 1062957271447273504) (lf 3422724115)) (node (lf 1433647) (lf 7379472332187444281368) (lf 1433647) (lf 1433647)) (node (lf 40136939708425) (lf 9297978767246163886132) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 140754334187576) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 783715955829489692) (lf 8707800042780114944038) (lf 118208171532423)) (node (lf 103916265447573) (lf 6715389547731715719196) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449698319) (lf 138552156323916) (lf 7449698319) (lf 7449698319)) (node (lf 974951) (lf 1152999579059339272) (lf 974951) (lf 974951)))) (node (node (node (lf 10000343173) (lf 3211543) (lf 9076861010750892507148) (lf 10000343173)) (node (lf 10625756967207516225560) (lf 1008913530592428078) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 864792845495894168) (lf 8265060166213724373022) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056395) (lf 137998641659924) (lf 2056395) (lf 2056395))) (node (node (lf 24740957888517) (lf 3227973) (lf 140747554947094) (lf 24740957888517)) (node (lf 128105521160359) (lf 14362894422) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819292319) (lf 8265006130714777223212) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 828752501791981604) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004465157) (lf 3473789) (lf 1071984262045827104) (lf 29139004465157)) (node (lf 16040452263) (lf 7527082313574408159256) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147913) (lf 9298122882434240004148) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 1130531063107223622) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 18143619751945) (lf 1008913529384468508) (lf 1153049060304551992) (lf 18143619751945)) (node (lf 31339772698647) (lf 7379508363183486566428) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 7986815033) (lf 1098953083653980168) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2617368583) (lf 3211553) (lf 6789140487533087719438) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 1135006070465912884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2056381) (lf 7895990182247599030312) (lf 2056381) (lf 2056381)) (node (lf 1810589) (lf 1130538756333289492) (lf 1810589) (lf 1810589))) (node (node (lf 13758734477) (lf 3211601) (lf 9076861016248450646038) (lf 13758734477)) (node (lf 7181017131) (lf 7084252369413516525592) (lf 7181017131) (lf 7181017131)) (node (lf 1597507) (lf 7379508373079091216430) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 140754334023716) (lf 15369543845) (lf 15369543845))) (node (node (lf 12147957909) (lf 711652308504789016) (lf 1153012775078117412) (lf 12147957909)) (node (lf 1581229) (lf 105563317338136) (lf 1581229) (lf 1581229)) (node (lf 44535388921869) (lf 9298077847537477845046) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877742) (lf 1130538760359821392) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12416393353) (lf 900827138461597726) (lf 8781695121958818873412) (lf 12416393353)) (node (lf 105015777091735) (lf 7896107269240841109532) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832672917) (lf 1130537656016338952) (lf 14832672917) (lf 14832672917)) (node (lf 9445872513900345131196) (lf 7674728314962298044424) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260675) (lf 9076437672385918910476) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 1008898686447255592) (lf 8781695128555888640080) (lf 990878240020267148)) (node (lf 35737953558553) (lf 7084324430306089467934) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 1071941932861472780) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9740205143286557491204) (lf 3359023) (lf 1153003977911222292) (lf 9740205143286557491204)) (node (lf 100617059360903) (lf 12886237248) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094009373) (lf 109962437656616) (lf 4094009373) (lf 4094009373)) (node (lf 17248821457) (lf 90170355646496) (lf 17248821457) (lf 17248821457))) (node (node (lf 9597722761) (lf 3514795) (lf 882806686598234144) (lf 9597722761)) (node (lf 11611234445) (lf 6641584554839210524696) (lf 11611234445) (lf 11611234445)) (node (lf 5839069255) (lf 112161863598126) (lf 5839069255) (lf 5839069255)) (node (lf 15503777959) (lf 891813891691561016) (lf 15503777959) (lf 15503777959))) (node (node (lf 87421443301523) (lf 1008913529116033048) (lf 9076734923155465437220) (lf 87421443301523)) (node (lf 64325255864341) (lf 7526983236581629083676) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 112163608428616) (lf 130306960629957) (lf 130306960629957)) (node (lf 13724936101522781798452) (lf 1108016358136594459) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1089541) (lf 3178765) (lf 8560027917512914272268) (lf 1089541)) (node (lf 18144022470681) (lf 1008900885470511148) (lf 1153055660998295662) (lf 18144022470681)) (node (lf 106115288719541) (lf 100066161770526) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1130517865209397262) (lf 1827037) (lf 1827037))) (node (node (lf 1006739467) (lf 3506491) (lf 8781541973183208931348) (lf 1006739467)) (node (lf 57728185999397) (lf 1008918477656555596) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592287) (lf 6715425585324827770924) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 138004547862560) (lf 1892547) (lf 1892547))) (node (node (lf 10134659219) (lf 3277173) (lf 936857579513495584) (lf 10134659219)) (node (lf 34637770711055) (lf 9297933715856727310360) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874309) (lf 105565196386356) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 1130517868833275972) (lf 15772246187) (lf 15772246187))) (node (node (lf 7895918115861830975622) (lf 878300893853155356) (lf 1153051258119880742) (lf 7895918115861830975622)) (node (lf 134702591025301) (lf 8264916049926136627228) (lf 134702591025301) (lf 134702591025301)) (node (lf 1504262754050588686) (lf 698134917183275016) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986667575) (lf 6789077433839769534472) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 6051198666989325418510) (lf 11074117765)) (node (lf 352291) (lf 1135002771931029550) (lf 352291) (lf 352291)) (node (lf 499755) (lf 9298122870339612098590) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 882790749048438804) (lf 6510321741) (lf 6510321741))) (node (node (lf 9887797112474035109892) (lf 3162439) (lf 7674584207470803320854) (lf 9887797112474035109892)) (node (lf 15637749925) (lf 15033720928) (lf 15637749925) (lf 15637749925)) (node (lf 1441187619047702584) (lf 7896107278036934131756) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 891802896575283236) (lf 7852564549) (lf 7852564549))) (node (node (lf 10182836931263069331460) (lf 3383707) (lf 1108015258624950304) (lf 10182836931263069331460)) (node (lf 96218744414351) (lf 9297969744653746339864) (lf 96218744414351) (lf 96218744414351)) (node (lf 13490495625) (lf 7527136373262611120182) (lf 13490495625) (lf 13490495625)) (node (lf 1067481769849749676) (lf 1130534361642156102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84626873552489231146975240) (lf 1134996726765027356) (lf 1153052358839484472) (lf 84626873552489231146975240)) (node (lf 65424633258023) (lf 9297969746852769595420) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728659) (lf 1130511267736879112) (lf 1728659) (lf 1728659)) (node (lf 206716105719864) (lf 6789140484234552836104) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 8560027918612425900046) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 918834384642531382) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2056383) (lf 7084360464600666636328) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 738675561106538518) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980775231620) (lf 3342675) (lf 1153056754604359702) (lf 7527046286980775231620)) (node (lf 11745452171) (lf 8264843990133075312664) (lf 11745452171) (lf 11745452171)) (node (lf 680003) (lf 7527091332868290822190) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535))) (node (node (lf 12147925125) (lf 783709901133471768) (lf 8781478931584518651940) (lf 12147925125)) (node (lf 3691421747) (lf 109961363914776) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 123157516910646) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 1071984265065775208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 253979) (lf 1008895937332641822) (lf 1153052359644790852) (lf 253979)) (node (lf 135802102669463) (lf 7896125283639350624284) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 140754333794312) (lf 65426781003799) (lf 65426781003799)) (node (lf 25636552814) (lf 7674737322161552801800) (lf 25636552814) (lf 25636552814))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 6789068428839538032652) (lf 1335429)) (node (lf 1302559) (lf 783720904101576748) (lf 9076861048134287851600) (lf 1302559)) (node (lf 3825655833) (lf 9297933719155262193694) (lf 3825655833) (lf 3825655833)) (node (lf 15101255881) (lf 698139315632504846) (lf 15101255881) (lf 15101255881))) (node (node (lf 9740205152083657170948) (lf 3391797) (lf 1044916484389994516) (lf 9740205152083657170948)) (node (lf 8486322024707362447522) (lf 1135014321366990912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559213) (lf 112161460944936) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 101158828113947) (lf 827427) (lf 827427))) (node (node (lf 1712271) (lf 3309923) (lf 1062950674377408544) (lf 1712271)) (node (lf 11611185293) (lf 7527028270378879615000) (lf 11611185293) (lf 11611185293)) (node (lf 1035945575462789314) (lf 123156980039726) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282128667113555558440) (lf 1044936279022436408) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615985504407) (lf 1134996726496591896) (lf 1153049058962374692) (lf 100615985504407)) (node (lf 93091568025198314593337364) (lf 9297870667660967264284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707800064226900869260) (lf 9298122893429356281928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664461493) (lf 140753864188020) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630585349) (lf 3293453) (lf 1153029266142167052) (lf 4630585349)) (node (lf 53328528793625) (lf 13087637548) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719513) (lf 7896071241543333707806) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 1130533258372415502) (lf 1810587) (lf 1810587))) (node (node (lf 11476770955) (lf 3408193) (lf 1153051256911921172) (lf 11476770955)) (node (lf 10920940896786378440740) (lf 13690830915) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 516151) (lf 8264952087519248678956) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 134150821412896) (lf 1925283) (lf 1925283))) (node (node (lf 14161207443) (lf 3424633) (lf 1098987168514752544) (lf 14161207443)) (node (lf 11142328842320922066958) (lf 7379481339386699038744) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912455614661) (lf 8265042163909842763828) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792429645) (lf 1130533261996294212) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7896026205551422750854) (lf 878307490923020316) (lf 8781541992974418231352) (lf 7896026205551422750854)) (node (lf 9002857885867424759972) (lf 6715398554930970476572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223437) (lf 698139315229851656) (lf 6510223437) (lf 6510223437)) (node (lf 135805928259798) (lf 738665108095631368) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 828740400520101902) (lf 13221798021)) (node (lf 1400995) (lf 918833285130903604) (lf 1400995) (lf 1400995)) (node (lf 516123) (lf 7084324435803647606824) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 936833944576983060) (lf 6241755165) (lf 6241755165))) (node (node (lf 11610988683) (lf 3293511) (lf 8560117995003019984918) (lf 11610988683)) (node (lf 12416524425) (lf 16912769148) (lf 12416524425) (lf 12416524425)) (node (lf 1441187618913452064) (lf 8265060173910305767468) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16443580645) (lf 1044925283906158628) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626131) (lf 3506559) (lf 140753461166112) (lf 99516339626131)) (node (lf 8781505959233624260750) (lf 7896026202248525037592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 9298023804341949300790) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 140750777180230) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462613) (lf 774706001822973982) (lf 8560181070686570725444) (lf 101715094462613)) (node (lf 93696104730989123407855654) (lf 100066027552796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2007251) (lf 1130517864806744072) (lf 2007251) (lf 2007251)) (node (lf 2072701) (lf 6789149491433807593480) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 1153011674090078222) (lf 13355786375)) (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 1400987) (lf 7084369471799921393704) (lf 1400987) (lf 1400987)) (node (lf 53332555735073) (lf 882790749182656534) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 3154239499) (lf 3490135) (lf 936838887815544864) (lf 3154239499)) (node (lf 24741897609229) (lf 6346391613663047041048) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1130517866820010022) (lf 7986798663) (lf 7986798663))) (node (node (lf 17044108140551) (lf 864780748853870616) (lf 7674728330355460833316) (lf 17044108140551)) (node (lf 12282405043) (lf 9298077831044803428376) (lf 12282405043) (lf 12282405043)) (node (lf 100344827885064449117683724) (lf 8265042170506912530496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986896947) (lf 140753058881640) (lf 7986896947) (lf 7986896947))) (node (node (lf 1269907) (lf 10603749406) (lf 8781587036667273412678) (lf 1269907)) (node (lf 7010591510958326464662) (lf 117658213859356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1540295949585891350) (lf 85221546655756) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 210014640652350) (lf 8560226073697495678984) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 936825693675978764) (lf 1335431)) (node (lf 10551816850933027127310) (lf 878300894926897196) (lf 9076861061328427384936) (lf 10551816850933027127310)) (node (lf 31339638497305) (lf 7895990176750040891422) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843353) (lf 738675560569667598) (lf 1843353) (lf 1843353))) (node (node (lf 10268778629) (lf 3473719) (lf 6789140490831622602772) (lf 10268778629)) (node (lf 1384489) (lf 963880277192015907) (lf 1384489) (lf 1384489)) (node (lf 12685058205) (lf 123156577386536) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 138001863180320) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1712265) (lf 3228009) (lf 140749836845088) (lf 1712265)) (node (lf 15906218125) (lf 6420241640352802766872) (lf 15906218125) (lf 15906218125)) (node (lf 1035945575395639430) (lf 7527091336166825705524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1049465172316979368) (lf 1071957876786708536) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985488019) (lf 878288799225069596) (lf 1153052357497307172) (lf 100615985488019)) (node (lf 134702591025331) (lf 7895963154052764991516) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436432399) (lf 117661435084876) (lf 5436432399) (lf 5436432399)) (node (lf 2023543) (lf 5534653800828964536328) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 3178773) (lf 8781587004781436207116) (lf 2483200005)) (node (lf 53330676293661) (lf 864786790463569966) (lf 53330676293661) (lf 53330676293661)) (node (lf 7084382990303170461848) (lf 7896107270340352737310) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1826971) (lf 1130538755930636302) (lf 1826971) (lf 1826971))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 936831191234117654) (lf 7453250302387237781643)) (node (lf 12416524455) (lf 1008923977362178134) (lf 12416524455) (lf 12416524455)) (node (lf 12953575607) (lf 7896026213243641315372) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 17181138976) (lf 1876069) (lf 1876069))) (node (node (lf 29139004465171) (lf 3375485) (lf 1062963868517138464) (lf 29139004465171)) (node (lf 11745452175) (lf 9297942723055982067736) (lf 11745452175) (lf 11745452175)) (node (lf 14027399367) (lf 8265060178308352278580) (lf 14027399367) (lf 14027399367)) (node (lf 13429720636300764741676) (lf 140750642962500) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31337759301653) (lf 963856087936163868) (lf 8781587028970692018232) (lf 31337759301653)) (node (lf 9002857885867424645268) (lf 7895990175650529263644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432137) (lf 85221278220296) (lf 14027432137) (lf 14027432137)) (node (lf 135805122822326) (lf 891787497707929608) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1543577607) (lf 3440927) (lf 1071934784021987342) (lf 1543577607)) (node (lf 29140078338053) (lf 963877534721294388) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564861) (lf 94569274638376) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1062934734143586324) (lf 16980386013) (lf 16980386013))) (node (node (lf 11610988677) (lf 3457357) (lf 8781541974282720559126) (lf 11610988677)) (node (lf 8560118005452542083208) (lf 6346382606463792283672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197728441) (lf 9298122878036193493036) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 1130534359360454692) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339658901) (lf 734172511369134104) (lf 6789149506826970382372) (lf 99516339658901)) (node (lf 1433769) (lf 7379562404179991855128) (lf 1433769) (lf 1433769)) (node (lf 15772262603) (lf 109963377180726) (lf 15772262603) (lf 15772262603)) (node (lf 909415) (lf 1062963871671484496) (lf 909415) (lf 909415))) (node (node (lf 12416393367) (lf 878300893987373086) (lf 8560226106682844512324) (lf 12416393367)) (node (lf 101717107957927) (lf 7896071240443822080028) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810581) (lf 1130533257969762312) (lf 1810581) (lf 1810581)) (node (lf 14020088509751603462204) (lf 8560117987306438590472) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 8707800029585975410702) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 1135014320695902262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548349) (lf 8264961092519480180776) (lf 1548349) (lf 1548349)) (node (lf 1585320401323032608) (lf 1130517865746268182) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 3154370575) (lf 3440987) (lf 140748494503968) (lf 3154370575)) (node (lf 59926403915789) (lf 7379409281792660979736) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 105564793733166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832447000599) (lf 900827138058944536) (lf 8707755005684329529380) (lf 47832447000599)) (node (lf 16308953267) (lf 138548666662936) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082885) (lf 8265060184905422045248) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056519836713138) (lf 1099008061853302892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 33537319477261) (lf 1135014319085289502) (lf 1153049061244076102) (lf 33537319477261)) (node (lf 9076653869361651826838) (lf 7084306415907579953182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134423) (lf 882790748511567884) (lf 14430134423) (lf 14430134423)) (node (lf 141304157438144) (lf 8781713103371979554824) (lf 141304157438144) (lf 141304157438144)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 6051171644292049518604) (lf 155653)) (node (lf 85837127663781805736280076) (lf 900827139132686376) (lf 1153052359779008582) (lf 85837127663781805736280076)) (node (lf 31339772813337) (lf 9297915704756752678942) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430036119) (lf 1130531059214909452) (lf 14430036119) (lf 14430036119))) (node (node (lf 22541666164741) (lf 3391789) (lf 9076870019049658892302) (lf 22541666164741)) (node (lf 96218610196615) (lf 1008911880586788928) (lf 96218610196615) (lf 96218610196615)) (node (lf 4094074925) (lf 7527172394363048755240) (lf 4094074925) (lf 4094074925)) (node (lf 15101305041) (lf 1130537656955863062) (lf 15101305041) (lf 15101305041))) (node (node (lf 11745222791) (lf 3440993) (lf 1071947978161569824) (lf 11745222791)) (node (lf 90673421238057828838834188) (lf 9297870665461944008728) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758931077) (lf 9298059828740921819182) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 140754334040102) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517438318590189256710) (lf 963877532842246168) (lf 8707800041680603316260) (lf 84023517438318590189256710)) (node (lf 64324987412517) (lf 6715326497336932417564) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306155323589) (lf 123158187999296) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566517) (lf 140753326931995) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335443) (lf 3260681) (lf 140746883858444) (lf 1335443)) (node (lf 999903581552459926) (lf 918828887084392492) (lf 1153052362329145452) (lf 999903581552459926)) (node (lf 4362543129) (lf 98966650126366) (lf 4362543129) (lf 4362543129)) (node (lf 761931) (lf 891797947900542990) (lf 761931) (lf 761931))) (node (node (lf 13490266249) (lf 3391803) (lf 8560117993903508357140) (lf 13490266249)) (node (lf 57728185999399) (lf 1135017070347386952) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564735) (lf 7895990184446622285868) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 127553751547936) (lf 1876131) (lf 1876131))) (node (node (lf 5570207763) (lf 3309933) (lf 1071964470836232224) (lf 5570207763)) (node (lf 25841409253391) (lf 7527046284777389129752) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874311) (lf 7527136372163099492404) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 891820488761327684) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782210711) (lf 783712101566103580) (lf 1153049059096592422) (lf 118209782210711)) (node (lf 134702859493557) (lf 7084324429206577840156) (lf 134702859493557) (lf 134702859493557)) (node (lf 7449665551) (lf 123159664394326) (lf 7449665551) (lf 7449665551)) (node (lf 974935) (lf 6789068426640514777096) (lf 974935) (lf 974935)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 1153051256375050252) (lf 11074084997)) (node (lf 1335331) (lf 11677319203) (lf 1335331) (lf 1335331)) (node (lf 864792845361676440) (lf 112160789856286) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1663131) (lf 1130493676355878932) (lf 1663131) (lf 1663131))) (node (node (lf 42333143932933) (lf 3260741) (lf 6789140491931134230550) (lf 42333143932933)) (node (lf 128104447402121) (lf 1135024764781297750) (lf 128104447402121) (lf 128104447402121)) (node (lf 12819226783) (lf 105564659515436) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 1130504672546062372) (lf 7852630117) (lf 7852630117))) (node (node (lf 10182728842672787832836) (lf 3506557) (lf 1108013059601661984) (lf 10182728842672787832836)) (node (lf 12819226767) (lf 7896017195049270280216) (lf 12819226767) (lf 12819226767)) (node (lf 14027399365) (lf 123157382692916) (lf 14027399365) (lf 14027399365)) (node (lf 139104127393965) (lf 1062958374113345606) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31338296188949) (lf 10940022812) (lf 9076861034940148318264) (lf 31338296188949)) (node (lf 65424767508519) (lf 7527082315773431414812) (lf 65424767508519) (lf 65424767508519)) (node (lf 12470512451469747699730) (lf 828747552714588168) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852597305) (lf 1107960283042938888) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4764852231) (lf 3244321) (lf 7231862345302922264590) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 1135014320561684532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564851) (lf 95668786282536) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 140754333892628) (lf 16980353229) (lf 16980353229))) (node (node (lf 95118293049477) (lf 3244369) (lf 1153051257046138902) (lf 95118293049477)) (node (lf 11745468587) (lf 7379400274593406222360) (lf 11745468587) (lf 11745468587)) (node (lf 565315) (lf 7527082325669036064814) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 828753601303609382) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626117) (lf 878288798956634136) (lf 7305739405685070168100) (lf 99516339626117)) (node (lf 1581225) (lf 9298023787849274884120) (lf 1581225) (lf 1581225)) (node (lf 59928820162629) (lf 8265105215404137693238) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877742) (lf 140754334384208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 828746454143238280) (lf 918821190502998046) (lf 1153049061109858372) (lf 828746454143238280)) (node (lf 135802505339063) (lf 8265042150715703230492) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443285653) (lf 1107970729612066824) (lf 16443285653) (lf 16443285653)) (node (lf 9445872513900345000124) (lf 8560172030501967134728) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 1152999579327774732) (lf 1106053)) (node (lf 990895282651873428) (lf 11275624488) (lf 1153049061915164752) (lf 990895282651873428)) (node (lf 4362543159) (lf 7527046288075924013086) (lf 4362543159) (lf 4362543159)) (node (lf 1843415) (lf 1130534357749841932) (lf 1843415) (lf 1843415))) (node (node (lf 9740205152082650513412) (lf 3408175) (lf 828743699054985236) (lf 9740205152082650513412)) (node (lf 127005875364007) (lf 12885450816) (lf 127005875364007) (lf 127005875364007)) (node (lf 8389107757) (lf 9298059825442386935848) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942032) (lf 137999715434528) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1171597) (lf 3539297) (lf 891813885987192864) (lf 1171597)) (node (lf 15906218155) (lf 6715371531134182948888) (lf 15906218155) (lf 15906218155)) (node (lf 5839052807) (lf 9298077843139431333934) (lf 5839052807) (lf 5839052807)) (node (lf 9076870068535266164902) (lf 1130512370469748792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615582834835) (lf 10939990040) (lf 1153035864822644772) (lf 100615582834835)) (node (lf 64324987297813) (lf 7895918118056491204636) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 9298077857433082495048) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549875) (lf 1130538762373087342) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 872488965) (lf 3195149) (lf 7674593209172499939340) (lf 872488965)) (node (lf 35736342749213) (lf 1008900880973979692) (lf 1153056760509939822) (lf 35736342749213)) (node (lf 101717107974313) (lf 9297978755151535980574) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 1044920335231418382) (lf 1810643) (lf 1810643))) (node (node (lf 2885787659) (lf 3522875) (lf 8781587009179482718228) (lf 2885787659)) (node (lf 57727112224777) (lf 1008918473160097859) (lf 57727112224777) (lf 57727112224777)) (node (lf 532543) (lf 7084360466799689891884) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 130849265942555) (lf 1892515) (lf 1892515))) (node (node (lf 12013707411) (lf 3252619) (lf 1044943972181000224) (lf 12013707411)) (node (lf 61026049777679) (lf 6641611576436974796824) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 9298023803242437673012) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1044942876092203076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026205551489900690) (lf 819744752848519196) (lf 9076870032243798425638) (lf 7896026205551489900690)) (node (lf 134702859460773) (lf 94568469331996) (lf 134702859460773) (lf 134702859460773)) (node (lf 1504262754050555918) (lf 1130480481410842632) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7986896983) (lf 7305586267904576503816) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 6051207674188580175886) (lf 13221601413)) (node (lf 417827) (lf 1135014320159031342) (lf 417827) (lf 417827)) (node (lf 499739) (lf 123155906297886) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 1130511268542185492) (lf 8389402717) (lf 8389402717))) (node (node (lf 9887797121270128132100) (lf 3211591) (lf 8560027923010472411158) (lf 9887797121270128132100)) (node (lf 101716168319113) (lf 15033172035) (lf 101716168319113) (lf 101716168319113)) (node (lf 11806208975238779568160) (lf 109962706092076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 1130512369127571492) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321931657363) (lf 3408255) (lf 140753326932000) (lf 86321931657363)) (node (lf 131403384971431) (lf 7084369463003828371480) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 7896071254737473241142) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930401964) (lf 1130537660177088582) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10330428900450345598996) (lf 1135014318951071772) (lf 1153055657374416952) (lf 10330428900450345598996)) (node (lf 65424633258007) (lf 7084369465202851627036) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309215443) (lf 891797947497889800) (lf 16309215443) (lf 16309215443)) (node (lf 2072827) (lf 7674584199774221926408) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 8781388847497343172622) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 963870386754863158) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1466539) (lf 7379508369780556333096) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 747682760361295894) (lf 15101321375) (lf 15101321375))) (node (node (lf 1171471) (lf 3359063) (lf 747687700647411744) (lf 1171471)) (node (lf 15772016811) (lf 85772107743256) (lf 15772016811) (lf 15772016811)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 891803996086911014) (lf 7986864231) (lf 7986864231))) (node (node (lf 6641530511650192507012) (lf 819744752580083736) (lf 9076626836764408348708) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 9298059816646293913624) (lf 3557187603) (lf 3557187603)) (node (lf 59928551661581) (lf 138550679928886) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 1130534363923857512) (lf 7986913395) (lf 7986913395))) (node (node (lf 221203) (lf 1008893184392585246) (lf 1153056757691367492) (lf 221203)) (node (lf 100617327796375) (lf 8265060165114212745244) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 698136016963354636) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640652350) (lf 8560181037701221892104) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 828739301008474124) (lf 1597573)) (node (lf 18144022421519) (lf 783720897659125804) (lf 1153051260938453072) (lf 18144022421519)) (node (lf 35737953542185) (lf 6715398556030482104350) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101255833) (lf 698140415144149006) (lf 15101255833) (lf 15101255833))) (node (node (lf 10268778631) (lf 3424565) (lf 1071938082556870676) (lf 10268778631)) (node (lf 8486285992611741450374) (lf 918844280247222307) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559197) (lf 9298077839840896450600) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 101165472088096) (lf 843843) (lf 843843))) (node (node (lf 1155209) (lf 3342691) (lf 1071957873766367264) (lf 1155209)) (node (lf 15906218149) (lf 7895963151853741735960) (lf 15906218149) (lf 15906218149)) (node (lf 963880284776317062) (lf 9298167915131978907694) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108541542600) (lf 1130531062167699512) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118208171548823) (lf 1134990677303123992) (lf 9076861023945032040484) (lf 118208171548823)) (node (lf 93091568025198314593222676) (lf 6346436651858344083484) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898132620) (lf 123158724870216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980549813) (lf 140754334679156) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1409392645) (lf 3326221) (lf 7674737324360576057356) (lf 1409392645)) (node (lf 53330676293663) (lf 1135001672419401772) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107875993) (lf 8265006123018195828766) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827027) (lf 1071941932995690510) (lf 1827027) (lf 1827027))) (node (node (lf 13624254603) (lf 3440961) (lf 1153055654958497812) (lf 13624254603)) (node (lf 11342766245) (lf 13691805772) (lf 11342766245) (lf 11342766245)) (node (lf 4228243487) (lf 98967589650476) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 138005084799008) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 1107994367903711264) (lf 7748434236364146507923)) (node (lf 11142328850567594852366) (lf 7527055291976643887128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13490512069) (lf 109963242962996) (lf 13490512069) (lf 13490512069)) (node (lf 68726792429613) (lf 1130534361507938372) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1253401) (lf 900827138327379996) (lf 9076689898154307928120) (lf 1253401)) (node (lf 9002857885867424759956) (lf 7084333436405832597532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 1130484879457419272) (lf 6510223433) (lf 6510223433)) (node (lf 135805928259766) (lf 747672307484590088) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 891790796242812942) (lf 7231862348606289805445)) (node (lf 1466531) (lf 918841538447507508) (lf 1466531) (lf 1466531)) (node (lf 417835) (lf 7379472340983537303592) (lf 417835) (lf 417835)) (node (lf 8389369885) (lf 1130517865612050452) (lf 8389369885) (lf 8389369885))) (node (node (lf 13758472331) (lf 3342663) (lf 9076626829067826954262) (lf 13758472331)) (node (lf 15637881001) (lf 16913031292) (lf 15637881001) (lf 15637881001)) (node (lf 12953575609) (lf 112161729380396) (lf 12953575609) (lf 12953575609)) (node (lf 15638241477) (lf 1130531060825522212) (lf 15638241477) (lf 15638241477))) (node (node (lf 10537312403) (lf 3539327) (lf 1108019656671526944) (lf 10537312403)) (node (lf 11745468585) (lf 8264961083723387158552) (lf 11745468585) (lf 11745468585)) (node (lf 15638012041) (lf 7527172402059630149686) (lf 15638012041) (lf 15638012041)) (node (lf 909419) (lf 140754334302278) (lf 909419) (lf 909419))) (node (node (lf 10268893333) (lf 783715955963707422) (lf 8781541999571487998020) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 9297978754052024352796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728661) (lf 1044920334828765192) (lf 1728661) (lf 1728661)) (node (lf 1711436585663037500) (lf 7305658325498614562824) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 9076626824669780443150) (lf 10134610055)) (node (lf 30239724216359) (lf 12215148598) (lf 30239724216359) (lf 30239724216359)) (node (lf 2056363) (lf 7379517376979811090472) (lf 2056363) (lf 2056363)) (node (lf 193520556802128) (lf 1130511268676403222) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 25840603750407) (lf 3539287) (lf 1044925280483049504) (lf 25840603750407)) (node (lf 59926403964965) (lf 6420178589958019465240) (lf 59926403964965) (lf 59926403964965)) (node (lf 1613893) (lf 7527136368864564609070) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1044926383417786406) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650343447) (lf 864774695835664408) (lf 1153029267752779812) (lf 30238650343447)) (node (lf 12148170899) (lf 117657945423896) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 109964048269376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 140754334580840) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 13087522846) (lf 1153035867104346182) (lf 1269899)) (node (lf 9076653869361651925158) (lf 9298122869240100470812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1540295949585793046) (lf 137998104789004) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 141304224555201) (lf 8781587002582412951560) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1044912086343483404) (lf 1597575)) (node (lf 10551816850382935736334) (lf 864785697394393132) (lf 1153051262549065832) (lf 10551816850382935736334)) (node (lf 3825639465) (lf 8264925058224903012382) (lf 3825639465) (lf 3825639465)) (node (lf 1646745) (lf 828747553117241358) (lf 1646745) (lf 1646745))) (node (node (lf 11342520453) (lf 3506487) (lf 7305649324896429572116) (lf 11342520453)) (node (lf 31338833174565) (lf 963880284506996808) (lf 31338833174565) (lf 31338833174565)) (node (lf 16980091061) (lf 9298167911833444024360) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 108862053597216) (lf 1892581) (lf 1892581))) (node (node (lf 114358739894408) (lf 3309929) (lf 891820483057057824) (lf 114358739894408)) (node (lf 103915460010125) (lf 6641602569237720039448) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 7896026217641687826484) (lf 1646665) (lf 1646665)) (node (lf 128108541313192) (lf 1130534360702631992) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 118208171532435) (lf 756694358065217564) (lf 8560118003799113007142) (lf 118208171532435)) (node (lf 134702322573477) (lf 8264898035527627112476) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449747527) (lf 9298122895628379537484) (lf 7449747527) (lf 7449747527)) (node (lf 974963) (lf 630578716770140168) (lf 974963) (lf 974963)))) (node (node (node (lf 4630683653) (lf 3195157) (lf 1153035863212032012) (lf 4630683653)) (node (lf 53330676293657) (lf 918829986596020270) (lf 53330676293657) (lf 53330676293657)) (node (lf 864792845495992488) (lf 109961766567966) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728715) (lf 140754333843470) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3547567) (lf 1044917583901622294) (lf 1155085)) (node (lf 11342766217) (lf 14362001443) (lf 11342766217) (lf 11342766217)) (node (lf 12953575599) (lf 100067101294636) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 17181925408) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944596496389) (lf 3391869) (lf 1071971067906097184) (lf 15944596496389)) (node (lf 16040452267) (lf 6715425574329711493144) (lf 16040452267) (lf 16040452267)) (node (lf 128107132035271) (lf 112162266251316) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639757) (lf 140754334285892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 18143619768329) (lf 963877533110681628) (lf 9076734934150581715000) (lf 18143619768329)) (node (lf 1499191) (lf 95667980976156) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 137997836353544) (lf 15101206733) (lf 15101206733)) (node (lf 1112522164304265398) (lf 936823494652723208) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617319431) (lf 3473695) (lf 1107963581577822222) (lf 2617319431)) (node (lf 55528894341157) (lf 1008913530995081268) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548467) (lf 9297933724652820332584) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 1130533258775068692) (lf 15101304989) (lf 15101304989))) (node (node (lf 13758472325) (lf 3490125) (lf 8781587010278994346006) (lf 13758472325)) (node (lf 1400875) (lf 6420169582758764707864) (lf 1400875) (lf 1400875)) (node (lf 17248559293) (lf 123156845821996) (lf 17248559293) (lf 17248559293)) (node (lf 15906676901) (lf 1130537657895387172) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537345173) (lf 702645109250031640) (lf 7305658340891777351716) (lf 10537345173)) (node (lf 1581231) (lf 7527136356769936703512) (lf 1581231) (lf 1581231)) (node (lf 13758980235) (lf 9298059833138968330294) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 1130533262801600592) (lf 7449927727) (lf 7449927727))) (node (node (lf 101715094446217) (lf 864780749256523806) (lf 8707800059272789360708) (lf 101715094446217)) (node (lf 101717107957911) (lf 8265006121918684200988) (lf 101717107957911) (lf 101717107957911)) (node (lf 2007237) (lf 1071941932593037320) (lf 2007237) (lf 2007237)) (node (lf 141304224719085) (lf 8781478916191355863048) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 1153049057485979662) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 918839882200670272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575925) (lf 100066832859176) (lf 4362575925) (lf 4362575925)) (node (lf 193520556703776) (lf 1044920335768289302) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 9961448981879698046982) (lf 3490139) (lf 828753594659684384) (lf 9961448981879698046982)) (node (lf 11068316684945203691532) (lf 7526983234382605828120) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 11953940559313576148996) (lf 9298023799943902789678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 1130534359494672422) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650327059) (lf 918817891968114712) (lf 8781541981979301953572) (lf 30238650327059)) (node (lf 8929043885775664726162) (lf 6198817663272125448220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 112163071557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 1130537662727225452) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521677) (lf 774711505823563816) (lf 8781713137456840015942) (lf 51129505521677)) (node (lf 9076653868811560468630) (lf 7379454321087469649950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038151) (lf 1130511268005314572) (lf 14967038151) (lf 14967038151)) (node (lf 141304157438144) (lf 9076861008551869251592) (lf 141304157438144) (lf 141304157438144)))))) (node (node (node (node (node (lf 155659) (lf 3195139) (lf 7674485122781442850828) (lf 155659)) (node (lf 85837127663780156267462668) (lf 918841537642201128) (lf 1153056757825585222) (lf 85837127663780156267462668)) (node (lf 3825655861) (lf 6641602572536254922782) (lf 3825655861) (lf 3825655861)) (node (lf 16577650839) (lf 1062934733606715404) (lf 16577650839) (lf 16577650839))) (node (node (lf 40134926082057) (lf 3457325) (lf 1153056754067488782) (lf 40134926082057)) (node (lf 100616656707719) (lf 1008913531800387648) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094074909) (lf 7896107275837910876200) (lf 4094074909) (lf 4094074909)) (node (lf 17248821469) (lf 1130538756467507222) (lf 17248821469) (lf 17248821469))) (node (node (lf 11745353871) (lf 3473761) (lf 1107976775717404704) (lf 11745353871)) (node (lf 11068532865973856010252) (lf 6346436649659320827928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8412634141899923931268) (lf 7896125293534955274286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 882806692436803640) (lf 16577781959) (lf 16577781959))) (node (node (lf 84023517546404981246148614) (lf 1008895936929988632) (lf 8781587017975575740452) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 7084261378811794538524) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724033677) (lf 9298167925027583557696) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 140754334613612) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597587) (lf 3293449) (lf 7305649320498383061004) (lf 1597587)) (node (lf 999903581552459918) (lf 918841537910636588) (lf 9076897092324469669996) (lf 999903581552459918)) (node (lf 3825541145) (lf 7379517371482252951582) (lf 3825541145) (lf 3825541145)) (node (lf 761883) (lf 1130512367651176462) (lf 761883) (lf 761883))) (node (node (lf 7379454317793297612932) (lf 3440955) (lf 1153022669609173012) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 963882476215304259) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592311) (lf 95669054717996) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 138004279394336) (lf 1925351) (lf 1925351))) (node (node (lf 3422740499) (lf 3285391) (lf 1107993268392067104) (lf 3422740499)) (node (lf 61026049810471) (lf 7895981166252251250712) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535120453641) (lf 7896071253637961613364) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 1130512371275055172) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145159) (lf 878297595318222876) (lf 8781713119864653971494) (lf 118209782145159)) (node (lf 101716973625493) (lf 7527046286976412385308) (lf 101716973625493) (lf 101716973625493)) (node (lf 1504262754050588742) (lf 138552827412566) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 974903) (lf 1153002877594271752) (lf 974903) (lf 974903)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 9076870017950147264524) (lf 13221568645)) (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 516157) (lf 9298077834343338311710) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 1130494775867523092) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42334217805837) (lf 3293509) (lf 7231862349700968775702) (lf 42334217805837)) (node (lf 12416524453) (lf 1135024762163740739) (lf 12416524453) (lf 12416524453)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 882795697320525860) (lf 7315693637) (lf 7315693637))) (node (node (lf 10182836931263069331474) (lf 3539325) (lf 140753058463776) (lf 10182836931263069331474)) (node (lf 16040583343) (lf 8264952076524132401176) (lf 16040583343) (lf 16040583343)) (node (lf 128107132035269) (lf 9298167918430513791028) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930598604) (lf 1130533262130511942) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 31337759285257) (lf 10469531676) (lf 1153051259327840312) (lf 31337759285257)) (node (lf 65424767508503) (lf 7896017197248293535772) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761491) (lf 1130504670667014152) (lf 1761491) (lf 1761491)) (node (lf 206716105818216) (lf 140746615422984) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 2617434119) (lf 3277089) (lf 7305649321597894688782) (lf 2617434119)) (node (lf 125906229436549) (lf 864791188308672547) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564843) (lf 9297942731852075089960) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 85222217744406) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093893) (lf 3277139) (lf 9076870023447705403414) (lf 112710479093893)) (node (lf 11611234443) (lf 7526974227183351070744) (lf 11611234443) (lf 11611234443)) (node (lf 581699) (lf 98967723868206) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1130504672680280102) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537312389) (lf 756694357796782104) (lf 7674674287159932289060) (lf 10537312389)) (node (lf 105564794618024) (lf 7896107267041817853976) (lf 105564794618024) (lf 105564794618024)) (node (lf 44535388872717) (lf 117659958689846) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040935598) (lf 1062977065811017832) (lf 16040935598) (lf 16040935598))) (node (node (lf 1269787) (lf 963859941058854942) (lf 9076861041537218084932) (lf 1269787)) (node (lf 101717107859607) (lf 109961632350236) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269451923604) (lf 1130538755527983112) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9445872513899808129212) (lf 8781532959386884407304) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 5534689831825006821388) (lf 1138821)) (node (lf 990895282651873420) (lf 13087604776) (lf 8781713142954398154832) (lf 990895282651873420)) (node (lf 31339772715033) (lf 8264916051025648255006) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761481) (lf 1130537656284774412) (lf 1761481) (lf 1761481))) (node (node (lf 79791760605869319544422404) (lf 3457327) (lf 891794094777696276) (lf 79791760605869319544422404)) (node (lf 127005875298439) (lf 13087801408) (lf 127005875298439) (lf 127005875298439)) (node (lf 8389107741) (lf 7896125290236420390952) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 91269867290656) (lf 843877) (lf 843877))) (node (node (lf 14026924173) (lf 3162467) (lf 936849882931986464) (lf 14026924173)) (node (lf 130303739125901) (lf 7084306412609045069848) (lf 130303739125901) (lf 130303739125901)) (node (lf 98531217821732469624815622) (lf 117659421818926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 936849887965347896) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 10201096216) (lf 8781695104366632828964) (lf 118207768879251)) (node (lf 93089501971846011145191444) (lf 8264852999531353325596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132676) (lf 8265105225299742343240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664576181) (lf 140754334629998) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 8707610877302113878028) (lf 1409359877)) (node (lf 53328528793629) (lf 1008913530458210348) (lf 53328528793629) (lf 53328528793629)) (node (lf 101717107974297) (lf 7379562407478526738462) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 1130531059349127182) (lf 1810635) (lf 1810635))) (node (node (lf 5033271307) (lf 3350935) (lf 8781695095570539806740) (lf 5033271307)) (node (lf 57728185999369) (lf 1008918479804039244) (lf 57728185999369) (lf 57728185999369)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 130852286480416) (lf 1990891) (lf 1990891))) (node (node (lf 14161191059) (lf 3375481) (lf 1062958370958917664) (lf 14161191059)) (node (lf 11142112669538808283150) (lf 6715398552731947221016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259970569) (lf 7527172400960118521908) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1130531062973005892) (lf 1941613) (lf 1941613))) (node (node (lf 7896026202252887867526) (lf 864780749122306076) (lf 1153052357631524902) (lf 7896026202252887867526)) (node (lf 134702322458773) (lf 9297933718055750565916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712209) (lf 698136016694919176) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 8781325793804024987656) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 738668406630514702) (lf 11074183301)) (node (lf 1351843) (lf 864790088998453300) (lf 1351843) (lf 1351843)) (node (lf 516147) (lf 138549069316126) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 891797948303196180) (lf 6510321693) (lf 6510321693))) (node (node (lf 9887797121271134789636) (lf 3227975) (lf 8781388851895389683734) (lf 9887797121271134789636)) (node (lf 128105521160357) (lf 15033983072) (lf 128105521160357) (lf 128105521160357)) (node (lf 1441187619047702560) (lf 9298059827641410191404) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6778560549) (lf 936838892849070116) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 3441023) (lf 1099009158747635744) (lf 99516071190675)) (node (lf 105015105872015) (lf 7379517368183718068248) (lf 105015105872015) (lf 105015105872015)) (node (lf 15638077641) (lf 8265006136212335362102) (lf 15638077641) (lf 15638077641)) (node (lf 9298226494919463764140) (lf 1107994370387132486) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330428896601853558792) (lf 756694358199435294) (lf 1153056756886061112) (lf 10330428896601853558792)) (node (lf 65424633159703) (lf 7527091322972686172188) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 1130512367248523272) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 8560027915313891016712) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 9002749776382260445198) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 963870381587324982) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1466523) (lf 8264952085320225423400) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1130494776001740822) (lf 14967038111) (lf 14967038111))) (node (node (lf 25840603750411) (lf 3408215) (lf 828752495148040224) (lf 25840603750411)) (node (lf 8633859947400709554314) (lf 9297861658262689251352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751))) (node (node (lf 1237015) (lf 819738699561877528) (lf 1153022670682914852) (lf 1237015)) (node (lf 7717953587) (lf 7896125281440327368728) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947140) (lf 7527172407557188288576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852679219) (lf 1130537662458789992) (lf 7852679219) (lf 7852679219))) (node (node (lf 1286299) (lf 1008913529518686238) (lf 8560226107782356140102) (lf 1286299)) (node (lf 105015642742935) (lf 112160655638556) (lf 105015642742935) (lf 105015642742935)) (node (lf 1540295949585891398) (lf 1130481581190922252) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 25636552766) (lf 8781541966586139164680) (lf 25636552766) (lf 25636552766))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 882782497342226444) (lf 1138823)) (node (lf 86440483642843358226989070) (lf 810742494416699427) (lf 9076870055333542608976) (lf 86440483642843358226989070)) (node (lf 35737953542169) (lf 7084333437505344225310) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430052505) (lf 85221680873486) (lf 14430052505) (lf 14430052505))) (node (node (lf 11342520455) (lf 3408183) (lf 1107966880112705556) (lf 11342520455)) (node (lf 8486322021408760414342) (lf 918844280247222339) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16980123837) (lf 8265105207707556298792) (lf 16980123837) (lf 16980123837)) (node (lf 843811) (lf 138001057775648) (lf 843811) (lf 843811))) (node (node (lf 14026907785) (lf 3178857) (lf 1098979471933243424) (lf 14026907785)) (node (lf 12684992653) (lf 8264898033328603856920) (lf 12684992653) (lf 12684992653)) (node (lf 1035937878814244998) (lf 138550143057966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108541542568) (lf 1062950677531951160) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 100615582834823) (lf 734173611149213724) (lf 1153051257985663012) (lf 100615582834823)) (node (lf 101716973740197) (lf 7084306414808068325404) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854107422429315212) (lf 9298167929425630068808) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547829) (lf 140754334695542) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 9076689873965052117004) (lf 2483134469)) (node (lf 35736342732825) (lf 1135014320024813612) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703129) (lf 105563719991326) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827019) (lf 1130534357884059662) (lf 1827019) (lf 1827019))) (node (node (lf 11476787339) (lf 3473729) (lf 828744798566613014) (lf 11476787339)) (node (lf 101716168335525) (lf 1135019264605519939) (lf 101716168335525) (lf 101716168335525)) (node (lf 516143) (lf 9297969755648862617644) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 135250333057056) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3187075) (lf 140750776483872) (lf 1220629)) (node (lf 11142328850567594819598) (lf 7895990173451506008088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147973) (lf 9298059832039456702516) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 1130537660042870852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 18143619768341) (lf 918841536836894748) (lf 1153030368606601272) (lf 18143619768341)) (node (lf 9002839869819446395028) (lf 7379481341585722294300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 698140414741495816) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805928128694) (lf 828737101985218568) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1105927) (lf 3359007) (lf 936826793187606542) (lf 1105927)) (node (lf 1351717) (lf 963869287243235380) (lf 1351717) (lf 1351717)) (node (lf 417819) (lf 7895981175048344272936) (lf 417819) (lf 417819)) (node (lf 1843421) (lf 1044920335634071572) (lf 1843421) (lf 1843421))) (node (node (lf 95118293049483) (lf 3375437) (lf 1153022669743390742) (lf 95118293049483)) (node (lf 15637749897) (lf 5829873772398985314328) (lf 15637749897) (lf 15637749897)) (node (lf 17248559295) (lf 9298077842039919706156) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 1062939682415673380) (lf 15638241445) (lf 15638241445))) (node (node (lf 12147925139) (lf 112163272884259) (lf 140753863868448) (lf 12147925139)) (node (lf 12953444525) (lf 100065759117336) (lf 12953444525) (lf 12953444525)) (node (lf 8560226109437932765320) (lf 7896107283534492270646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960495) (lf 1044949473161969744) (lf 7449960495) (lf 7449960495))) (node (node (lf 101715094462601) (lf 810737553727979550) (lf 9076689904751377694788) (lf 101715094462601)) (node (lf 93696104703966975552176150) (lf 7379562406379015110684) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14161584277) (lf 1130531058946473992) (lf 14161584277) (lf 14161584277)) (node (lf 1711436585662906428) (lf 8560036922513145774088) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 1153022669206519822) (lf 11208351879)) (node (lf 56628003282983) (lf 12214362166) (lf 56628003282983) (lf 56628003282983)) (node (lf 2056347) (lf 7527091329569755938856) (lf 2056347) (lf 2056347)) (node (lf 1585320401323032608) (lf 891797948437413910) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 2080497671) (lf 3359067) (lf 1071946878649925664) (lf 2080497671)) (node (lf 33538124849165) (lf 6641539518842936737816) (lf 33538124849165) (lf 33538124849165)) (node (lf 11953940561512800755778) (lf 7896071250339426730030) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 1130531060959739942) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836387863) (lf 878307490654584856) (lf 7674737337554715590692) (lf 47830836387863)) (node (lf 16308936883) (lf 9298122867041077215256) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939107644646129676) (lf 9298059838636526469184) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662515) (lf 1071986464089030764) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 1134996726899245086) (lf 8781695123058330501190) (lf 1286173)) (node (lf 9076653869361651925142) (lf 123155772080156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419007622332438) (lf 738675560435449868) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249042656) (lf 8781695088973470040072) (lf 17249042656) (lf 17249042656))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 1062926485121400844) (lf 1204363)) (node (lf 105014031999119) (lf 864785690951942188) (lf 9076870068527682142312) (lf 105014031999119)) (node (lf 3825639449) (lf 95668115193886) (lf 3825639449) (lf 3825639449)) (node (lf 15101141145) (lf 1130504671069667342) (lf 15101141145) (lf 15101141145))) (node (node (lf 13490004101) (lf 3522871) (lf 7674584206371291693076) (lf 13490004101)) (node (lf 22542605918217) (lf 1008916280780783688) (lf 22542605918217) (lf 22542605918217)) (node (lf 12684992669) (lf 138549740404776) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 138001997414432) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3342697) (lf 936856480001851424) (lf 1204243)) (node (lf 130303739076749) (lf 6715389545532692463640) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 8264961099116549947444) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108407095464) (lf 1130537659237564472) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 118209782145171) (lf 774708756574732316) (lf 8781478932684030279718) (lf 118209782145171)) (node (lf 134702322573461) (lf 92369446043676) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436399631) (lf 123158993305676) (lf 5436399631) (lf 5436399631)) (node (lf 7986896983) (lf 8559919828922833928200) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 8707908114877520871436) (lf 4630814725)) (node (lf 10625612834976808796184) (lf 963865983540813870) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 864792845495992472) (lf 9298059819944828796958) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 698140415546802196) (lf 2056403) (lf 2056403))) (node (node (lf 24740957888523) (lf 3178821) (lf 1071939182068498454) (lf 24740957888523)) (node (lf 15637749927) (lf 14362632278) (lf 15637749927) (lf 15637749927)) (node (lf 12953575583) (lf 7379562415175108132908) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 747687708499165220) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004497941) (lf 3416479) (lf 1107999865461932064) (lf 29139004497941)) (node (lf 12819226791) (lf 7084360455804573614104) (lf 12819226791) (lf 12819226791)) (node (lf 15638012103) (lf 9298077846437966217268) (lf 15638012103) (lf 15638012103)) (node (lf 139104127639725) (lf 1130517868967493702) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31338296188951) (lf 1008895937198424092) (lf 1153035866164822072) (lf 31338296188951)) (node (lf 31339772796967) (lf 9297942725255005323292) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 738675560167014408) (lf 15101206729) (lf 15101206729)) (node (lf 7986913385) (lf 1044909887320227848) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 140747018076174) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 12080930868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548459) (lf 7084333443002902364200) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 1130534358286712852) (lf 1810637) (lf 1810637))) (node (node (lf 11611119757) (lf 3359055) (lf 8781695096670051434518) (lf 11611119757)) (node (lf 3154485291) (lf 6641530511643681980440) (lf 3154485291) (lf 3154485291)) (node (lf 17248559289) (lf 9298167914032467279916) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 1130538757407031332) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190661) (lf 878287699444989976) (lf 7674593222366639472676) (lf 99516071190661)) (node (lf 12953428137) (lf 7896071238244798824472) (lf 12953428137) (lf 12953428137)) (node (lf 1053954476615417994) (lf 7896125297933001785398) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909359) (lf 1130534362313244752) (lf 909359) (lf 909359))) (node (node (lf 10268876937) (lf 864777994370547742) (lf 8781587035567761784900) (lf 10268876937)) (node (lf 135802102669491) (lf 105563585773596) (lf 135802102669491) (lf 135802102669491)) (node (lf 1613973) (lf 1130534357481406472) (lf 1613973) (lf 1613973)) (node (lf 141304224719069) (lf 1153022668803866632) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13356032135) (lf 3424553) (lf 8781713106670514438158) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 918841539252813888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 8265006128515753967656) (lf 4362575917) (lf 4362575917)) (node (lf 15101321425) (lf 1130531059885998102) (lf 15101321425) (lf 15101321425))) (node (node (lf 10671480971) (lf 3318163) (lf 891803990382395424) (lf 10671480971)) (node (lf 11068532865973856059428) (lf 7895918115857467949080) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758963909) (lf 7896107279136445759534) (lf 13758963909) (lf 13758963909)) (node (lf 15638257831) (lf 1130537658029604902) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832446984211) (lf 918841536568459288) (lf 9002902910864219226148) (lf 47832446984211)) (node (lf 1482805) (lf 6346391615862070296604) (lf 1482805) (lf 1482805)) (node (lf 112713566560397) (lf 9298077853035035983936) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566579) (lf 1108015258624950299) (lf 8389566579) (lf 8389566579))) (node (node (lf 33537050976269) (lf 864783498371137576) (lf 9076861042636729712710) (lf 33537050976269)) (node (lf 1515577) (lf 7527028273677414498334) (lf 1515577) (lf 1515577)) (node (lf 16577716439) (lf 1130512367516958732) (lf 16577716439) (lf 16577716439)) (node (lf 17248813248) (lf 1153051256106614792) (lf 17248813248) (lf 17248813248)))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 8781289767206029213708) (lf 286739)) (node (lf 846763051944411276) (lf 963862690173468712) (lf 8707908152260916215888) (lf 846763051944411276)) (node (lf 35737953558569) (lf 6715389548831227346974) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 1130533258238197772) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9740061028098481635332) (lf 3506477) (lf 6789077440436839301140) (lf 9740061028098481635332)) (node (lf 127004935774343) (lf 12885426211) (lf 127004935774343) (lf 127004935774343)) (node (lf 8389107765) (lf 8265042157312772997160) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474257) (lf 140754333909014) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 783713206178758790) (lf 3490145) (lf 140748628738080) (lf 783713206178758790)) (node (lf 11611234469) (lf 6420223625954293252120) (lf 11611234469) (lf 11611234469)) (node (lf 1630279) (lf 8265060175009817395246) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1130511270958104632) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517546408279848181766) (lf 1008889885857701912) (lf 9002947946860493013028) (lf 84023517546408279848181766)) (node (lf 64325255864357) (lf 7379409283991684235292) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323533) (lf 138551351017536) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727329300533) (lf 1130537662861443182) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 7674584201973245181964) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 963864884029186092) (lf 1153056760375722092) (lf 8191210140077751713934)) (node (lf 94298575369917379513745432) (lf 7527091324072197799966) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1558296054108602394) (lf 936833944174329870) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 1138699) (lf 3473723) (lf 1153029266679037972) (lf 1138699)) (node (lf 31338833158153) (lf 963882483530252364) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592303) (lf 9297942734051098345516) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 129752774836256) (lf 1990887) (lf 1990887))) (node (node (lf 5570224147) (lf 3482023) (lf 140750642249760) (lf 5570224147)) (node (lf 61026049810447) (lf 94568200896536) (lf 61026049810447) (lf 61026049810447)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 936856485035114564) (lf 16040943787) (lf 16040943787))) (node (node (lf 6715326495144419672198) (lf 810737553593761820) (lf 9076861025044543668262) (lf 6715326495144419672198)) (node (lf 134702591025317) (lf 7895981168451274506268) (lf 134702591025317) (lf 134702591025317)) (node (lf 1504246260973486094) (lf 138553498501216) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986798679) (lf 6124994647185017716744) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 10000375941) (lf 3522841) (lf 1153052355886694412) (lf 10000375941)) (node (lf 319523) (lf 13087653934) (lf 319523) (lf 319523)) (node (lf 499763) (lf 117658348077086) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 1130504671472320532) (lf 1810525) (lf 1810525))) (node (node (lf 9887652997285959254020) (lf 3342661) (lf 7305649325995941199894) (lf 9887652997285959254020)) (node (lf 11342749833) (lf 15033172003) (lf 11342749833) (lf 11342749833)) (node (lf 11806208975238779568160) (lf 7527172396562072010796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 891802890870751259) (lf 7315693605) (lf 7315693605))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 1071986461069115424) (lf 10182836929063844724740)) (node (lf 16040452239) (lf 98966247473176) (lf 16040452239) (lf 16040452239)) (node (lf 15638012101) (lf 138550545711156) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413930598572) (lf 1071965573368102982) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 31338296188937) (lf 13087506460) (lf 9076870042139403075640) (lf 31338296188937)) (node (lf 30239992635415) (lf 98966515908636) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990867) (lf 882790748243132424) (lf 1990867) (lf 1990867)) (node (lf 206716105818168) (lf 6125057697579801018376) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 7674584203072756809742) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 864791188510081078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564827) (lf 6715425583125804515368) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 137998775877654) (lf 16980353181) (lf 16980353181))) (node (node (lf 112711552966797) (lf 3293523) (lf 1153052356557783062) (lf 112711552966797)) (node (lf 15772000427) (lf 7895909108658213191704) (lf 15772000427) (lf 15772000427)) (node (lf 614467) (lf 7084369475098456277038) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 882796796832153638) (lf 7047274567) (lf 7047274567))) (node (node (lf 12147990677) (lf 774702703288090648) (lf 8560118002699601379364) (lf 12147990677)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1466419) (lf 1466419)) (node (lf 51132727140365) (lf 9298122883533751631926) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040902830) (lf 1130533264412213352) (lf 16040902830) (lf 16040902830))) (node (node (lf 237595) (lf 963877533244899358) (lf 1153051260133146692) (lf 237595)) (node (lf 135802102669479) (lf 9298059818845317169180) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 140747891343368) (lf 1761367) (lf 1761367)) (node (lf 9335178535360133824700) (lf 1153029265873731592) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 666609712812425228) (lf 1204357)) (node (lf 8117414155484147122316) (lf 1134999473396146216) (lf 9003074071839315427408) (lf 8117414155484147122316)) (node (lf 3825655849) (lf 94568603549726) (lf 3825655849) (lf 3825655849)) (node (lf 1761433) (lf 140754333827084) (lf 1761433) (lf 1761433))) (node (node (lf 9740205152083657170950) (lf 3506479) (lf 936830091722489876) (lf 9740205152083657170950)) (node (lf 6715398561535624495238) (lf 1135012667535679552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559221) (lf 8265060171711282511912) (lf 12953559221) (lf 12953559221)) (node (lf 827459) (lf 137999849668640) (lf 827459) (lf 827459))) (node (node (lf 1171593) (lf 3195235) (lf 1044936275599491104) (lf 1171593)) (node (lf 12684992677) (lf 7379454317788934766616) (lf 12684992677) (lf 12684992677)) (node (lf 127008023044231) (lf 9298122879135705120814) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047028777) (lf 1130517868027969592) (lf 7047028777) (lf 7047028777))) (node (node (lf 87421443301511) (lf 13087473688) (lf 9076843009546522525732) (lf 87421443301511)) (node (lf 93091568025198314593337380) (lf 86871887822876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117504253868195217548) (lf 117661166649416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980549861) (lf 1130538762775740532) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 7674674273965792755724) (lf 2483101701)) (node (lf 35736342749209) (lf 11544059948) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719529) (lf 7527136360068471586846) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056413) (lf 1062934733740933134) (lf 2056413) (lf 2056413))) (node (node (lf 9597722763) (lf 3375425) (lf 9076861015148939018260) (lf 9597722763)) (node (lf 10920724715757726105608) (lf 13691543628) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 4228309023) (lf 7896017206044386557996) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 138004682096672) (lf 1925315) (lf 1925315))) (node (node (lf 12013723795) (lf 3408249) (lf 1071965570347876384) (lf 12013723795)) (node (lf 11142328850567594852390) (lf 7084333434206809341976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729796874249) (lf 7896107282434980642868) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 1062957274601717828) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7896026205551489900678) (lf 864776894858919964) (lf 7674737348549831868472) (lf 7896026205551489900678)) (node (lf 6936804533563976614036) (lf 6641611578635998052380) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 1130481580922486792) (lf 5436448841) (lf 5436448841)) (node (lf 135805189939383) (lf 1153003977105915912) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 747675606019473422) (lf 13221666949)) (node (lf 1368227) (lf 900827139937992756) (lf 1368227) (lf 1368227)) (node (lf 516139) (lf 6715389554328785485864) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 1130512368053829652) (lf 8389369933) (lf 8389369933))) (node (node (lf 10537246859) (lf 3260743) (lf 7305658333195195957270) (lf 10537246859)) (node (lf 128104447385737) (lf 1135030259721961539) (lf 128104447385737) (lf 128104447385737)) (node (lf 1441187619047669792) (lf 7896125292435443646508) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906709733) (lf 1130517866685792292) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268876947) (lf 3473791) (lf 1108016358136594464) (lf 10268876947)) (node (lf 131403384938639) (lf 7527091320773662916632) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399305) (lf 105565330604086) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413527748780) (lf 1130538759688732742) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84122774184073) (lf 756691603313459230) (lf 7674737355146901635140) (lf 84122774184073)) (node (lf 93694038668630720082395158) (lf 7896026204447548293148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728709) (lf 936833943771676680) (lf 1728709) (lf 1728709)) (node (lf 2056427) (lf 1153011673687425032) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 9076536752677232869390) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 963877534855512118) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2056371) (lf 98967321215016) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1130504671606538262) (lf 1843297) (lf 1843297))) (node (node (lf 2080497675) (lf 3424599) (lf 891802890870751264) (lf 2080497675)) (node (lf 1417261) (lf 6198817661073102192664) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 9297978763947629002798) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 936839992360697894) (lf 7449927719) (lf 7449927719))) (node (node (lf 17044108140563) (lf 878301993096364056) (lf 7305793448880598712356) (lf 17044108140563)) (node (lf 7717937171) (lf 112160387203096) (lf 7717937171) (lf 7717937171)) (node (lf 100344237589254090412032012) (lf 7896107289032050409536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986896979) (lf 1130538761970434152) (lf 7986896979) (lf 7986896979))) (node (node (lf 1302683) (lf 10940039198) (lf 8707800060372300988486) (lf 1302683)) (node (lf 135801968320663) (lf 9298077833243826683932) (lf 135801968320663) (lf 135801968320663)) (node (lf 1540278906820018198) (lf 1130484879725854732) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 25636487230) (lf 1153030365385375752) (lf 25636487230) (lf 25636487230))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 891789696731185164) (lf 1204359)) (node (lf 10551816850933027127318) (lf 810742501865848876) (lf 8781713156148537688168) (lf 10551816850933027127318)) (node (lf 4362543157) (lf 7527055295275178770462) (lf 4362543157) (lf 4362543157)) (node (lf 1843401) (lf 137998239006734) (lf 1843401) (lf 1843401))) (node (node (lf 13490004103) (lf 3424567) (lf 140747420729364) (lf 13490004103)) (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685058221) (lf 117659019165736) (lf 12685058221) (lf 12685058221)) (node (lf 876611) (lf 107762541953056) (lf 876611) (lf 876611))) (node (node (lf 1712269) (lf 3211625) (lf 1107986671322202144) (lf 1712269)) (node (lf 15906349229) (lf 92369177608216) (lf 15906349229) (lf 15906349229)) (node (lf 8486466154191170060422) (lf 7084369478396991160372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 1130533261190987832) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782161559) (lf 711654507528044572) (lf 9076870031144286797860) (lf 118209782161559)) (node (lf 101716973740181) (lf 7527028272577902870556) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898083468) (lf 138551887888456) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135041812513980596) (lf 5460866824533992112136) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 8560226075896518934540) (lf 4630618117)) (node (lf 53328528777241) (lf 864786796906020910) (lf 53328528777241) (lf 53328528777241)) (node (lf 101716973658265) (lf 9298023791147809767454) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056415) (lf 1130537656418992142) (lf 2056415) (lf 2056415))) (node (node (lf 13624270987) (lf 3506497) (lf 891795194289324054) (lf 13624270987)) (node (lf 128104447402149) (lf 1135019269370642508) (lf 128104447402149) (lf 128104447402149)) (node (lf 516127) (lf 7084369473998944649260) (lf 516127) (lf 516127)) (node (lf 8929278100447367282850) (lf 138005219033120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944596496403) (lf 3219847) (lf 1044949469739221024) (lf 15944596496403)) (node (lf 11745452199) (lf 95667712540696) (lf 11745452199) (lf 11745452199)) (node (lf 110514274869385) (lf 7896125296833490157620) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944845590604) (lf 1130538759554515012) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13745439023113) (lf 963859940924637212) (lf 8707800052675719594040) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 7527055294175667142684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1513262256791060552) (lf 1130485978969063432) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1112522164304265398) (lf 882780298318970888) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 1044913185855111182) (lf 1006706695)) (node (lf 29140078370853) (lf 963869282075697204) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834534455200006170) (lf 8264916056523206393896) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305037) (lf 1130531059751780372) (lf 15101305037) (lf 15101305037))) (node (node (lf 10537246853) (lf 3391821) (lf 8781532967083465801750) (lf 10537246853)) (node (lf 128105521160329) (lf 6198808653873847435288) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953559225) (lf 117659287601196) (lf 12953559225) (lf 12953559225)) (node (lf 16443613413) (lf 1071946881670430756) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657349) (lf 1335363) (lf 140753998102560) (lf 86321931657349)) (node (lf 1433773) (lf 9297978751853001097240) (lf 1433773) (lf 1433773)) (node (lf 630859) (lf 8265042165009354391606) (lf 630859) (lf 630859)) (node (lf 7449960495) (lf 1130531063778312272) (lf 7449960495) (lf 7449960495))) (node (node (lf 10268893321) (lf 810734798842003486) (lf 1153030369411907652) (lf 10268893321)) (node (lf 93696104730989123407757334) (lf 7527136358968959959068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810629) (lf 1062934733338279944) (lf 1810629) (lf 1810629)) (node (lf 1711436585126035516) (lf 1153012773199069192) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 1153029266276384782) (lf 13355835527)) (node (lf 56628540153895) (lf 1135007169977540662) (lf 56628540153895) (lf 56628540153895)) (node (lf 9224227824150015983770) (lf 7896026211044618059816) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802080) (lf 1130512368188047382) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 3154239495) (lf 3391835) (lf 1107975676205760544) (lf 3154239495)) (node (lf 59927477723173) (lf 7084261376612771282968) (lf 59927477723173) (lf 59927477723173)) (node (lf 11953832472922519257092) (lf 8265006131814288850990) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 1062940781927301158) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830433718279) (lf 900803493189935128) (lf 8560181053094384680996) (lf 47830433718279)) (node (lf 12282388627) (lf 123155503644696) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114897932) (lf 7896125303430559924288) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880275) (lf 1130534364192292972) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143888187405) (lf 1134993975838007326) (lf 9076843028238220197958) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 138548935098396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134471) (lf 1130504670935449612) (lf 14430134471) (lf 14430134471)) (node (lf 17249042624) (lf 1153049057083326472) (lf 17249042624) (lf 17249042624))))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 1071933684510359564) (lf 1335435)) (node (lf 855771350710796430) (lf 878307491996762156) (lf 1153052362060709992) (lf 855771350710796430)) (node (lf 35737953443865) (lf 9297942726354516951070) (lf 35737953443865) (lf 35737953443865)) (node (lf 123159665246360) (lf 882790748645785614) (lf 123159665246360) (lf 123159665246360))) (node (node (lf 11342651529) (lf 3277113) (lf 8560027921910960783380) (lf 11342651529)) (node (lf 57727112241189) (lf 13423370312) (lf 57727112241189) (lf 57727112241189)) (node (lf 16980091053) (lf 6641611587432091074604) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 114359611818016) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3178861) (lf 1044942872669356064) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 7084324427007554584600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259987013) (lf 100067638165556) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 1130538758749208632) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985488007) (lf 878296495806578716) (lf 1153022670817132582) (lf 100615985488007)) (node (lf 103916265447589) (lf 6641602571436743295004) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449747471) (lf 9298167931624653324364) (lf 7449747471) (lf 7449747471)) (node (lf 7986896951) (lf 8781289765007005958152) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 8781713105571002810380) (lf 9463472261)) (node (lf 10625756950164884652056) (lf 1008901984982138926) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 833265998702641304) (lf 7896125284738862252062) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1728667) (lf 85222083526676) (lf 1728667) (lf 1728667))) (node (node (lf 42333143932939) (lf 3195205) (lf 1107967979624333334) (lf 42333143932939)) (node (lf 101716168335497) (lf 14362001475) (lf 101716168335497) (lf 101716168335497)) (node (lf 12819292335) (lf 7896071249239915102252) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 1130494776941264932) (lf 7047258181) (lf 7047258181))) (node (node (lf 29138736029701) (lf 3441021) (lf 140751447654432) (lf 29138736029701)) (node (lf 11745419407) (lf 7379508360984463310872) (lf 11745419407) (lf 11745419407)) (node (lf 13490512009) (lf 117659824472116) (lf 13490512009) (lf 13490512009)) (node (lf 130307900154029) (lf 1044943975603830854) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759301641) (lf 1008892084880957468) (lf 8781695115361749106744) (lf 31337759301641)) (node (lf 31339772796951) (lf 7084360458003596869660) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159329734856) (lf 747682759421771784) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913337) (lf 1071931485487104008) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1543626759) (lf 3522847) (lf 6125057700878335901710) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 12080144436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548443) (lf 7379481348182792060968) (lf 1548443) (lf 1548443)) (node (lf 2072797) (lf 1130537656821645332) (lf 2072797) (lf 2072797))) (node (node (lf 13758603405) (lf 3457359) (lf 9076843001849941131286) (lf 13758603405)) (node (lf 3020251147) (lf 6715317487938654404632) (lf 3020251147) (lf 3020251147)) (node (lf 1153027620231151800) (lf 138550008840236) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 140748495478820) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268876933) (lf 734173610880778264) (lf 8560036937906308562980) (lf 10268876933)) (node (lf 1417385) (lf 8265006119719660945432) (lf 1417385) (lf 1417385)) (node (lf 1679437) (lf 112162400469046) (lf 1679437) (lf 1679437)) (node (lf 16040935654) (lf 1130537660848177232) (lf 16040935654) (lf 16040935654))) (node (node (lf 12416393365) (lf 878307491057238046) (lf 1153035866970128452) (lf 12416393365)) (node (lf 105015777091751) (lf 9298023790048298139676) (lf 105015777091751) (lf 105015777091751)) (node (lf 2007189) (lf 1098963530357309448) (lf 2007189) (lf 2007189)) (node (lf 141304224653533) (lf 7305793433487435923464) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 9076861011850404134926) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 963875879145439267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575901) (lf 105564391079976) (lf 4362575901) (lf 4362575901)) (node (lf 17248821471) (lf 1062934734277804054) (lf 17248821471) (lf 17248821471))) (node (node (lf 11745222795) (lf 3375457) (lf 936839987327189024) (lf 11745222795)) (node (lf 11068532857727317475340) (lf 8264852997332330070040) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 125907840344261) (lf 8265042160611307880494) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 1130538757541249062) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447049751) (lf 963859940656201752) (lf 9076689887159191650340) (lf 47832447049751)) (node (lf 31339638579237) (lf 6420178592157042720796) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886871693) (lf 117660629778496) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679221) (lf 1108015261108060268) (lf 7852679221) (lf 7852679221))) (node (node (lf 51129237020685) (lf 900812295390167080) (lf 1153051260267364422) (lf 51129237020685)) (node (lf 35737953558581) (lf 8264898036627138740254) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038103) (lf 936833944040112140) (lf 14967038103) (lf 14967038103)) (node (lf 141304157438144) (lf 9076870015751124008968) (lf 141304157438144) (lf 141304157438144)))))))
set_option maxRecDepth 524288 in
private def p38717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c661229318a757091c9d553b38c06145a9d8c00f0016069a9d7c00b03514eb612382a104f64d5c04653ab8dd2019413e451189da14429d4c247023e06e41e0827d030a21dc9d3c92510850ee603b8514876b0ee422d83b4a54b01f495253a58c0214429d1c5450da61c4a0d7c1ab1a56122c65541ab890211ec23e8cb4802f06bc00b81aaa7434e849d190f3054e443a9d1c2ab055a43b29d0cfbd1f6a0aa47d8539f849a0124133539d8952188a9cdc4190802104c5a55399884a108459e474f825205aa3a5c74f0d3a1d2a9cbc941110b249c442539585ba0cca9c9c6e104dd17562ea8644a7231c843b0538f8ee61e5a112c45f08b219ac112538d87c60f7423b42978982130c14b538b897e0fc29c4c12903514e1e34d93858d3a1d823dcc8ad1239097e122803505f2097a3dac7cb0ff11a9e3da86a70f7104c60f781310c894e0e0a99378a7031c1c14b537f92a622ae22b88bb11554df61e9937b929a225e4998896a6f31984267420d83da08322e3c5c70ef14dde12882e5004d4d3e9a7808ea6eb1bdc3af5373878609f29b8c3210ec54dbe00c86b6a6db0d043818762a6d70d143b0536989d61414006855ca6cf13743fe53658e021d7a9b1c4e500d214329b0c3470ec924a64928928a6bf0dc423b535d876e110a9adc24703760f34043935984fa4d5e3b3881ca6ab0afc381806f05254d4e045886990d24d4649b881ea69b4d149a6808aa69f23249a6c93510394d2e7af87bd1ec14d2629785231b993f067e087bd1f854d1e78e83851cbd1dde35b87cd0eee19129a2c4e5048e21cc464827d0f5214329a1c5470e254d0637b8714a67f0024433893510014cf630b87fe9277129c26448119276204499dc9010ced4ce658b870f16d124c649f87c71027204c498533789021f4a99ac4e309f14cce4339331926a2322997c6310c86163a407c80f118d4cb61e18c72a657070c0fb8aeaa65335cc61d822f16d14c9e122825e970f2f545c3822f15c5421e0e081bb038e421a71ec1c1037638f2992c6f70e254c8e1e68b0aa6371b5c3ed931b0e8d4c8627186bf0a5213e298fc82d10d54c761858476a6371fdc1aa8764a6330e14360803904c14c5e3c987e2a62b155c324856ea49f130492746238c4619da989c65d09fa163a988c1e9095e05cc10b530f83d212cc07c8218a5d7129c975478b8f1e1e2c35b530d8f461fa2985c48b0e6a1f5a984c6790c4713342bbc907121222da111c1ef044515c62b886230aed4c1e2f89305a53a2162981c6310c5208923f2c6630fc94c0600280030aca0322165c24d00861b7c1d382cb04d94bfe0048807900e201228cc07b0a314bf633c92fb8fde4be691a88fe908b24cc422451989da181c3828518a5ef093c1f282c105294bd6360825ea5a313b496852f38c02145a978c24f0dfa0af414952ef87de4b62976c37107e54bae24084cca5d300740d452e7825206b244fc925113d4b5e27692d6a5cb13ac1268051004d4b8e2e28644a5c324dc41d4e339c6a38cc32252df8dc2014428252dd91fa231296dc93710d14b663b987b6a5af180c29c8512a5ab14ec969c6fb25754b4630185390a2d4b3e0958476a59b18043db4871901e21c2965c027017307cc05c52c9867a0cdc23b52c589da144a95dc4ed0a29492627692c490ab4aec42a48dfa492237a963c7210ebd4b163848514a5871c1c14a52c1849e0a5a95fc12f034d4af624e820aa577252447f52b982ca054c013415f829e057c01352b78d5a1e5a105c66104154ad62768518a5674a7c33c52b189da1c2428c529b83da4a6a957c5c50bc920b6495882ca53307b494c48dd92922372956c8c3107b249441e492192562482955c6570b1d4aa63e587e4a54f24dc45f52a58e120a52951c92112562302475c94911d54a864258900902b205446f4883927a220a94fd23d120123c648488f0a53b204c477489b91e2242444d529383da4a4a94dc6652533124c1065297918a23f443748518cca2142919c699246622f2949c66725254a5645f8937122d4a4e250820ca52312ac25a8cf0a51f1e0c24387d48e3b48d43f6471b8e361a6c38e528d84ae43b2945c6a70d5a1d7a944c69b0d3a1d7a943c8171285251e37f87b29037206c4a387eea50b1fb4941d23512714a064a5927fa47a49c62429270888f132422383d2a4fb105c264527b87f611ac1a8527984a2094c23b5277899648c43f7527590e624d445e52738f96127c3a187e6a4e3194c3c187d4a4df1294929526d9162212e49e884aa4d749642645269890211f466641318262088a933c8b1112324f4448526589de13c4322526386d20e42930c37124bf0b8c24b8476a4bb079c3298200a4b7105c3c184c90fa6496691e88b0a4af108c20b8b3ea4ab12640ac84cea4a70da41e952518ca61f52927c1ef0322088a926c6d10e25492e4338767926a21ca3b2c7650d4a1d9a486c9531173132440cc8191171200e401890d0d314926493894ea48f1fbc922c3332487253c446c927111922264a48888a48304a4013523f83de089291ec93d127548ee45792399292215291bc95110bb242442e52359292251a919c935121948c64a38949115d21460f680e7093a083240bc81710a113462508667041707b40ad820a899f07b4105444589a21114267522f83ce193423f8239040148b60f484a9042d) (ReplayFast.packedGroup 6 0x2349ab9462a8cf0a8437a9358a8cb0a6486481b31f96459402a93ed011a209447e887928c60af48ae546387824fc2a30c7730f65517e27686fb0a821452a2ec24f2549516e0e780a4a8b3084c8335457a13a45948c383b507122cfaa2ac3e90f464622a29d09d036a43c2041d1810106511c7e5544d8aa65132a28c1f70285513e3539188a89b0b5c38d544ba13a409c76690f103ee51145715449821e5012a23c2d5288551163308208a887154c38d5385a30a4e1438a486384262fea2a5c54b10c5510649a883ea87f0f0413e533d89d6012c99e49478bba177c4a39170a87b0e84221543b87420e5c23b4091848e0242a1cc71f0e714ab695684faa86f047c0c2543586fa0e8484e811f028d50ce29e943185a61c6aa11c6fb09da14f49d95421867e4bc2a0ec6a90d56009a9fac4e5079a4f049f893dda7ba234299ec58b0a094bce3699422918b0234016909c8d1f13b437c853d25e5020e8c080830d1e4fd48ae829905424594462871b0a8e45c43649187267a462aa0dc339061602d4176533d89ba4cf2a07d18727f3176c8b853f58d1e0a6435c93df8dfa1c529a1c05b0786506c13e49478d92461a347d40f0d1a45d402e894722ea1a3c8c4805d0d724fb4045882511fa21e49ef915d27e20f0c9a153df8d724fe2347c68f22e94d0ea0e91648d1f017435c868f0d1a4fb4045881f104e209440e8937115a23f449a880511a621e441f850d0bce4f7c8ae93e70ee64d0a9efc24f28421ae438a93ed0d724f7c9a1d1870d924d0c8b853df8d221a3c3b987b707760a041f790c9037e029c08f934d8bbe42724a3c6fd0df245748c493ed269923168c186c522e21b0ca174083a302251c04186cf0532231498ec6fb0e292316041943322ea50d435286fd0dee457414c82a122ca462498e88c5079a43240ec93de918b50c4462531d8e36151c8b893ed048e4624378805d09ca1b3c7678ecd077623149fa8321097e09fc43a887b126e22b445f88d309f24f042af90c90e920f6c18b931ca7eb4fd48c5490f926e243c34c53f583663b3c76684dd06ca110c18b830b06e211dc1f093f4918b4fb4123918523121bc402e88c50112209447e88790eae09fa99ec7db267950d636782990e2950ce367829928171be438a52f7849e0a52919c6fb0a6a218e36987188107503c8ba805d23060a64a05916525ee457443186f70df2461438f88c5010648cca18c1b327bd48ce8c186f7230a1c7c37c91890dea091c27283bb2466232c468893711fa243c45f88790d3209fc1959067286245c427c856b0216409aa18c76b285f176c8c352338dee461438f86f923121bd412384e50a1a509c8b884fb0f3a48caa13c5470e3523168c486f5048e017427293ed0112207c4138937115a243c469943090c70a648c18863036623149efd3df088123168c1886327da4bdc8ae86f5048e017427283bb284e462438a869d0da61b448b891870ed650bc46288fd122221e434c827f0e3e4dc48c254318d321e74286542f89ca13eaa16c3a928574274a14c1c121e1509e1f493f5a7964322431d3ed25ee457437a805d09ca022440f8827104a20744108937115a23f449a892b121e22fc40288d310f220fc431850d0bce509ca1487b723124f0486481d90882005c9fa84c5042219bc12090f0a8531a7c38a5427848e0eec13f8321284e43241f491890e2a1a743688763230e46143b5871f0d31509e053811f27ee427297bc05d09ca093c37e92f7052a43241f391892782232449a881d00ba4fb49e58088a81745d414c82a122ba093c37e940aa84b1c848c25373848e016c048c6f326e5023e39087488003023c0008090a84714d43895421a2ca0b04973c3e7052907460e892e6a83f1bdc3b1541d85a61c52a0dc873126a20749f6808aa7fb1b3c9fe4947a302503c4a3541989c6505e01884faa82b091c13e82790dde0c843b29184a8270bac23b5351a6a222faa08c03127a5503e37d940d89da14f428a4947928e45d2a01d2890e29251e02e918127da022c41288fd10f2251c1dd93f1280645729fac61f0a8e4fd2a01d1810dfa093ca01940b85264f94a04c33f280f4614a02c5a320cd500e15e9180a803461c9ffc7730f614ff637e93f9857a1c529f8c2470dea09f24a3c05d27da022c41388ad11a613949fc90c9278246244a3915d0dea4fc29fcc81d126a4fe29fdc6fd25ed4fe69f791890de24d148ae824f0dfa0af414a53f78bba4fd627d9170814f06040048211014e03bc0839066928f1bf44a393f30dda4a2c8c253f389ca4fc69f1850ca7df181435353ed806200b484e93eb8bba45c29acc247037e0f049ac808ea7d3071c878494789ca1edc4a385e7230a1bb428653e789ca091c37a827d0a1a0eec2f387b6a69f4d3c28653e586824bc29f1c5e70d4d0c5641388ad123a1c42184c315061211da9f0d2a711954f7e26e918aa7bb23f443c53db8a3e1c429ecc6ff27af1eec2ffc6ad0ed117e62ff85f90c894f562d19184a7a7138c36484faa7a301f492453cf89c6019c28f85eb27874f049e18184a79b01640c2800301194f2e0dd90f0a7930f349d553c78d7e45c29e2c4e50a1a060c9e1d3a7119d4f0637885eb0a194efe04693bd91fa20929ddc1d700da02921fcc70500e2145a1fbc3f708c60fe29dcc05f0426060a9dbc6d10e314ed602f80a90011)) (q (ReplayFast.packedGroup 6 0x50a403e915d26b24f22a14c0831f961ee429391750a3614b48b884eb0a25506e27593a58e0a4e92a0bd1651f961ee4041852d22e2020c9fcc7c3285d4fa627186bf09f525de15c9446923b49b426345ff80fa4ac22f0c5ff0f6117562f085d4918b0eec1e6915d057251723dcc0831f961ee42f388c50c02462430190c90f8245947678ecd0f7a462c8c3891d22ba4f241e6887310ee24d4492881d10864f2c9e6491d89ba093c03e870905724a9414983d925920e8c30784428f7323147e589770f72016c47c82b922b92096123832b04f51ee64128fcb010624748c487bd230e177c3dc491d904a2314a0d90c900f625dc7e583e927d25192412c8c52836432403d89771f96020c40f8827104a505c49b88ad11fa457445f891d10f2091c374827d0776074484e802d2852462404187bd230e4fe4041942d8d7e1c42a14c0830e0a4ea496c8533230e45c435e942589c613eaa0dcfcb28364f2ca32541b8106209447e8879282e45749e494292755505e40f8937117e23142768fcb010601f438485170a6645c4a00c4e30d7e505a4bbc97722c94f1e123827c92ef25dc462534f848e1ba4a1f497781061f048c48705280123167e5917500ba4f1c04186e709ca25dc2f3850d119224d440e88c511a223f443c934f0c0a51948c487bd230e462c26e942b22ba091c13e83bb285a10f29a7d0c91f9645d44bb85e727964d3aa03c72528354d3e04186e709ca3f2c02e934e918b06cc0ef88c4a69b0f9c3838295052201d4a035345893611da4bbd175278e509486481d912ee46247e5805d01061b9c3de918b230e1374a15915d268a24d440e946521e207049a6542b85720f94220542592ee46248ba93c71f96017427293f5278217ac8ae88c9057224d440e93cb011a2c4c01681df213925de8ba93c712ee0fa435353e983a250aa4bbd175278e25dc8ae90c91f964f2c86494650106209447e8879284a4eaa9e3d165278e45947e593e928cb00047e553c781061b9c41388ad123a020c3e191870e22176c9e347b787de1eda9c0c079049e0fbc9c05451867e501e1a094068f6f020c3e187b70ee6461aa00c0830f865002a23c24f288d513603d851291f3016ca26824f22b923be31388ef126623e2a26c05b00b24574864944787ca4a92a19c0b30c8950c61f493eea8534624a12c3bb0d4d4b9e38392e6a7ab020c37384e50a1a179c9ea54238f8246229eac0830f861f048c391890ee6460638387b08f7342740169429011914563dc882683b7076c9ea4083a302020c28d85150e35505643d8699115a244a9fbc51b2575145628a82d323014eb603d94228ba7174c32253a989da01ec3038516a6b701949d448a185aa1c5a28ad3ad23021bec041851b09da22840388514914322848ae91651f960a8402d93ad23024fdc03d90c9282a1b4c8b88031284a4624379935b21e150960419181275a1bec276851b274950569d691810df64e1404153f7a75a020c28d92d323014eb69fb93aca807043c8334835926a20d29fbd18101064fb628d9430a7cf02a407d53ad8106146c8c093ad128e3f2a9ebc1dd27ab010405253ada2ea020c29091710bba45d4450915d2302459415093ed00d242740e293ad0df246249ac8090a75b45d48c080830a4245c436993858a361c4a9acc873126a20740434005800a0602450d1810106146c15e871a9047252445084568507210c4928822810746040418283286601ec038807d1f9601548ae9165054243240df83c125e645c4018808d104a23f443c9414a5e71bec979434b85424d62141c08323020a0ca26834aa6872be49c28b30869746041a5808290771a9438a469586761c9c3b1434b869601cc833828322ea168c8c286f705a6500a1a5cfcb21924f2c1a543978d5a1ec21a5d0f11f964fb41a5807f219245d427280550112207c49b88bf10760e5c34a909c872f047c9f6810b28a2409a1a5cfcb0506015403c8075268601e486493cb05064fb403a906700f2432416086fd22ea015400c84e51d9e3b340448827115a234c9e085a3231246141f3843f08820a4424784bb069611dc1cb8375213a1edc2f38182a687419c8648fcb268645d29c2c4c3043d060e016811f030602229a1c1b327da077c84e811f0112060c2f385eb231225de1f386a68507511c141494785aa1c6a141d1751f964d0c8b28055050601e4039915d20ce4fb49f486f5054213949d6808d06420cac4138825230a22b447e86f711a621e4286809127e2179c8c483bb27ad0a0e9f6916500aa43244a3828322b9251e0df94688507459486481bf27da139402a8089103e0a0c49b88bf0d2b251c9fb4283a13a047c03a90670dfa459427280550032006c40f8827103a24dc4568935117e201441d88d3107e4f048c482830a8e45c427d814707121ae4362918723061dcc2d194250d6d060e40e8935107e209c45688d3103e24dc40284e50a1a060c34a80ef00110a0e84e811f00ea419c37e805512ee515c00493b70ee60a1414187b71662179c0768182a68745d402a938500f201cc8ae91651f96419c37a82a1048e06cc9f693ad011a0c841958827104a461445688fd26861bdc4698879231217fc9f353c38bd60f149e15385a2ea01548b28fcb2192519c8ae807520ce1bf4a32801927aa01d483386fd0512168c9c253d585220d049ea54698542) (q (ReplayFast.packedGroup 6 0x4c6c1779183018e3f2c419880f09f10e8614180a7010645d43e184250822461c1ec85db22e20a548ae83dd27e222fc84e42958742020a141c0a72192514c8ba8083100a060c86480a7036645d47678ecd050645741ee916505a213ec8c4918b09ba0a54220844306e20f8c23b9449230a1bfc34a4283830643240539175049e0a0c466892b0226043c41b90f1204e419c0de80a90426459407d83210b464d548c24283a2ea4f54141916490f71b6499e48738cd6187a421c4bf24c1136648488a8852b1364a1e428383061ee48c482bf00de093c05381b3010645d437384e50a1a4f042f390c907ca0a541478703050646121ecc0830d7a1afca0740a7814e45d404183d9100b147c9f547b980de0afc46243d9814e060c0ee917507b245741ee916503a2432427d918923160b4426e844107c643240c18ecd021e419c878821f04262c023dbc8ad10f513ee04187bd27ea462c8c382990752137422141d18306020c03685df230e1ef48c483e90c0a07421eec0830f860f721ecc183014e020c03783d922ca0afc46291890f7a0f762ef918687b3060c03780830f82462415d87b887431f048c487070c0a1eda1ccc2a3269d09f61ec8476814f09f48ba818301063b340f080a70a3e45c42ed91870e1e1ef48c4918b05a2043c26e88cf21e2419c22090c904260f8c10f8aee814f09f41d0915d213a020c8ba84e509f6432443980a7230e1ef48c4918b230e060c0f0909d09ba110422183dd076e0e648b885490226512a1ccc0830d7a00ec9569434814f21cc0c181e11d9e3b340538805077609cc21f844107460e642698477108651248c2484386762cda402c1830bb645c401d811f03c2091c04186e709ca4f3c8c48b5507ba0f8c952827f10ea21dc49b8925100a210c004818101de500a952c183254a46141959402a54b020c0c185db22e2047c9e7918903c23b3c76686ff2586110c26b92a4a587020c08f93cf23121bfc7678ecd07464a9623b872726e13f2e0c1856b0226409a41fc6ff0f61029e0c185db22e200ec08f80830dce4fd48c480a721e220fc9e28213280520fe1dd93e2814f020c2ed91710d7e1b9c05393da89f742740c18873119e45c401d80830dce139441f850d119624dc0c188cf22e2020c35f84e509f520fe2f3883f03060784a2a8b5491f350c48c4487385a2060a41fc3bb0f52513a053c24701061b9c2728183122e245449b8935100a20fc4398009030209fc0768321014e01ac83348cf808a15249dd43a1830609f415f806f22ea020c0f083a10a36147c052804522e10e860c1827d03c20afc03788c52312093c84e808322ea1b9c7678ecd0f7a461c2ed91710742432408f85eb278a4f3c1dd828f087e11042478399097611dc878834928b10e860418183057e01bc46291890f7a461c0f0824f22ea3b3c76683e5051e0a5421f84410e06123c1cc84bb230a11dc1a494048507005c082940484fb4594041917504fa147c9fc917084fb459484e808322ea1b9c0c182832192075c1d091710d7e233c8ae824705461f048c488bf04fa0eec9f748bf8076139443a893709f722fc27d48cf83060a0c864808300da45944649423049e0fbc96148c98576060a1d0c1830bb61524a2b4283a2ca42748ba8183023e23248c4828322ba01bc1d087b88507020c15182828f7345d438387b8919313949e147b9849e514414943a1a13a45948ba818305320a0c15d915c8507020c272934f0f8621d48c389370bb622fc8b886bf007613ea0c1c0831f961ee414c82ad22ca060c02e88f922e9060e7e580830f720ab48b28299054a45740c1944721924f2c0418fcb0f720a948ae8299030601f438482ad22ca3b3476793b309ae0a0c1d081df08850a0e0418fcb0f720a948ae818300fa1c2484e93f71f96020c3dc82ad22ca0a64152915d0306511c864824f00fa1c24149833f20ce4a941dd90f1023e00b41098181050602220c1c08322ea3f2c3dc82a522ba093c15691650532060c97390c883073f2c9e5808322ea1b9c2728fcb0a4e060c2f3850d119e249442188c9126a20743dc82a522ba4d6403a90670112000c9a65359810645d437384e51f96149c0c185e70a1a233c49288430f720a948ae824f0532505c0019358a82f3f2c04191750dce139429381830bce14344648935103a02229a6d3b921e1060e0418fcb22ea1ee4152915d049e0ab48b2829903064b9e1f2807925cd060e7e590c9279643240c1909d0bba4d32a04c24f07ce1c1c148534d9f96020c3dc82ad22ca43240c1909d03be45d4293870d0aaa2d949a685eb23114ece127829505260f6496453ab8bba15520c1d1752756060c9a691888307020c7e587b9054a457403a9067036e149c2f58182a69b020c7e587b9054a457412782ad22ca0a649a653ab9f9606dc08f808322ea149c27287b9054a457412782ad22ca0a644629189278217ac467892510864d660c283bb25cf0a5414787032811231612792e68f733f2c04187b90a3614b4293917122ea13ac462805500b601648ae90c90e124eca462cfcb01061ee429691710bba3f2c04187b90a5a45c429391750a36231430184eb289923167e5909d005a505c04187b90a4e45d428d90c9023e06dc9ac85e70c02462446281851086249443b93ab27a245729acc0831f961ee429391750a5a45c428d941b2312) (ReplayFast.packedGroup 6 0x230c41e8142847f020c96f823f0b3a409211fc08310e62f040ee81b3047e4b7c86284e32052017c05480370aca167484d92e7023e0324414882d100223043489334a18b16748b74865a55a461a11fc23f23164b44961423fa5be43142ce916f204a43bc97380370aca02a410980c9105e21942d9823ea18b431c28e90c4a63300dc3739187262f4f8428653158c76163a965c2bb00de409a814c59d218d34b647188c0978340a4696900303ba07842ed9049209a418483683b503ee0e2447c8bc09a5b40a4022808325be07740f085db0b3a34b2767c2210c664b2a696c3b5204a43bc8b1909b22fa45e476783890412199469652f58cd60882973d02521de07dc84d52df80e24b1296bc09f0e354b46038892aa597087c110846308ca18d409992caa0cf16748335029928e21cc04192d100e201bc916902923054b46968906903c2176c83087c320d94b4696b887301064b148c19029204e4b442919066a5a316748bb50cb8ab602e2765cec91d96191284fd0cb0a46431a814c1e124a207740d992d109ca148c03190cb2052457c84f83c1023e084c0548033048e06049d38008a4f712fc93d52d781064b5c283859d24594b5e04182d1258a4b468bb92510bb61f0c8be509d8aca4cd2439c06d213a003c0eb81a9035a1304439923ea587419428e9062a57f409c87841ff8b3a16648bb8ec7204a45bc84d915b0152138c8c3824700c222f44608801106a20b40918121260203ec0ff81fd06460ca41f152ad900222f2952d29528594a2ea1686bf0076245c939d2a7284949be3808516a4c30cac6805251a2ce148c8b1522da0d2148c832517fa2fa1ef48bf518ba0d214a48315189a7ba23328c3c565264145e62af85650ad245bc8bc91858db214128c1d0f30a4643ba84ed09d27753b3e1fe83b521364094767917ca2f7033c0135175a5124c928b8d28b107d4576335923ea13b01b4041835922ba42728b2cb69047635ca8aec76521e1427696280830eca4272878c59d0b3641aa864c08322ee14a48b790250bba23e4995909aa13b4194833c59f22f5409e1a08fcb8e060a4a767c1f707122f02574c66f0c3d252641e8008927b2d7c57f822b15d124de575893584722d82499c7090a2d24ae37d8516924f03b497f492585724eca489c2332739178637f85e092231c8498d40a789d6029a450c6f71141242603493f4920f13949e048fd80d2518a47dc24525e923de3e5931691eb16c498a420183ce080210ac1e9042908660f4821884c70914131425d848a0972130c24504c1080e0f38202840b079c10244f589c613d227bc4e309ed22ee1ff926e843707a410d421783d2085a13fc24704fd09e612382788a1b1394286427b848e09ea44ec8bb1139217e45d885e90a722ec42948479176211a473c90911cd236e4848906915b242446d480d915a2032413c8ad104d229e47e88a6901723f440548d191fa2342418c8fd1061236649388d890ff249c43f48939266224a43ec93310f9239649e88e4901324f440448d7927a235a313c9490c4d229649288a490cb249443248e39256238a415c9371055200649a88008d33244c34c48e992221a62313c8f50c4d239e47d862691cb23dc31345c391d2170a453c8e70b85229647285c288af229422b48a3914e115a404c8a308ad0026404800890032004004480b90160022406c80d00113b36356874691f307b4a2248cd80d24fc21fcc4ed07f10ee627683b8852f093c14b48c9849a4e4a2e3c7cd0b8d097e363825e8fcb1f2c3f248a985524c62420c07b25ad20de03d92d0826707c409947798f9a1de2176c25105d90a4e12782928523093c148455d89de1572407c2332459081e0f68206841307b4104420f83da083a137c24d04dd09b6126826c84d30934134426b849a09aa147c24f051d1cae3e7872a8fc71f2c3f147e18f961f8228bc4ed0a2d0dee129837a84cf0934133422183de0882113c1ef044d087e0f7821e8fcf1f2c3f34807891a4942282c4eb0a091a5638293a88b0b01e49fd434d84a2501a1a4c07528410a5627592de8307198c93940a78b0a1412041c8070d2a45d4053806922ba093c03190670306020c0368ecd1d9e203c14a916507ca0a3c082834d06924afc23b843f091e110214ac0830d2a45d40538069052a4572419c0270d520a4a407c69522ea029c03488c922b9201e34a9175014e01a48ae80830306075414a9164900b062401346958306020c289c06d09da14fc301851289f703f401344f980de093c15d833f0525020e27c8183010601bc864806709b245d227cc183010601bc05384d98e120f6629f92ba810743248ae83d901050f8e313845709b223ea1ecc18300ca029c038853f07b2060c16881db28a50f660c183d928050f7627685e70a250f660c18065014e07448c483cd048e060c0f080a70a7e01c416881db014a044c84e8029008a43c4813811f22e2084c2718181276a201c4204083a19245748b2808300ca029c0c181d128450e8638092ba850714fc038924883a314fc276860107f1029e04191750506029c28f91710bb6461c3e187bd11f24592053c3a122ca0a0c05381b3010645d427281831d9e3b341ec81d1213a0b444679171007650c48c487bd2316461c26e844108860f841ed83a308ee044c087944921e2409c833918503ee02a419d872706ca)))) (q (q (ReplayFast.packedGroup 6 0x469c8e19193260301f4384892525df0c3c1cf8266a5cf218c7fd80a925ce464c14e91a700fa426e2cf909aa5cf1bec4318ffb00560a6436a826b05de032c2af92e723ca1594908853b0e2d4b9e29a8504a5a3218c7fd802b05324b0c90c8349234e0a7402d82a1232602248e186d5103e09b495383a7244a48cc9e991e4a58701dc14c88631ff60a948d3833f257f1c2414952ad8b364844952c5a3022241fa587c30708ed0c6e4318ffb0636464c14e91a7055648641a4907f2442045c587526fa3fa168c83f526190c63fec928c1bb22910c6e14c88631ff649848e1831b234e0a9492852618532218c7fd82ad24a34864188916286370a647c08f7f06360c44135939f0d361a741ca89252592005414882ed07be11da18dc39f063548b603780a4a317200441480caa30f4cd494a8710a2ff00ec1c28260a2fb01941e093c6a2f31b7c136517786e212fc1fa516f8d364aea8b2c0e10b2106360c6813283ab01b40ea80a4a2c71b54135515ba5b643c648b8710800b017c41a9441000a03ea877c03d0d9a50941c290c7918e21c413050c585ae029284dd2d524210c6e18d8266a0df4ee48a450678dfa1b54832d2f7052609b4421826aa0931b8413647eba6fe1faa767c59f20fd2d36370826a961f167c90848638232043c83f921110c64122571c31104d5218e087907f10c614fc2a7906723f9218e8328b4d215e046408992112292410443191c305a2078438d921915c606d487093bb119e010c8f285912326159414f8c8295c742bc8a4904103ee2c3c571829f040e464c24e849913ff010c1334863969a42bc8a48113208207dc83281c310c60b1c04f919315c60e141038499167d218e8a48b4d215e070c0899065021e41fc38d92190546280c58789ff012602640eb8ecf10c64382832d0650a3641bc84d871b2431426e28d85230a5247f48f28071008a176c052922503c21f0c8e1506f85aa0b4490c91c30a5241a67e591e4969b01040ee906923fa01c429f80a502320b549089219169a14a48374b4da0d247f4038804103ba14fc05282d123860aec8d3914906b2043c83f9261244249bc30190e1037a2d32834c10f20d241fa837c5dd23c941a608c90678b3a4842832c1192421418e038945ea0c316748fe5049a34e4b2c2cf9220969b05b415d82d1013e028c8d383f723860f045a65025a6b64382801c83d10d93f2e2ed87c324493b1e0ac84990cca133a392c03d2849165e37482a504f516462c8862d0b2d176601d84f689f704a427d9388869f0d3c7e545d3a54a2382186c5d90ba5060608f81b9030107fe38392ee823b04740ff40b1861a1c9405848738cee2394480486586e20eba2e3c70705250de61bc85c68b330bac35b42c38266009a058c0b105d9047608e806f01060aec8139067023a01bc958423f8dee427a08ec11d03ff08fc28d80830aa614fc2a4906920ca418c089900311c2159446088e321e207fc83085b70cde4d9c83841ff8f821f0c439906e823b08fc2a980830b3a0472093c5632641047608e823f010641240ff853f22ee3b1c87790c70b32049c0899024824f084c0308126823b08fc04181130b3a04740ffc53f22b5047682484e309e6075c036853f22ee409492880a9006e0b0c432909b023a0a8c0ff81ad22c60fa42ef917ea09314fc824509f8d9e1c52093c0a911c20b0c45e88c1024e049441a882d01f64c04194832303f207ec1f142c389c6018412382c2a1370184123821101f206a400b811d0776202c43c827ea0db212c917505f88ba0832825c3db03590e660328398a09315248b7487390e641b2814c6570b192196123859d10ca138c8b7486581520184928859d22de00dc47088bd0ece20049e3811d077606b2161c0a9006e219211fc23f01060b0c037893320ca0aec95f423f858601bc11f893301064f94833423f858601bc499823f010640a40528029008a00fc020859d22ee45bc81288e10aca02a4460882d25ce0322814c2bb058530960aa813291c300dc8c348738ee620fa161c9470585152e2a58c3902e635522a5c17902ea30921fcc1790a190b0e1fc906910e6412c161823f0a964ce4470861f25ea30ea470c1751b1d152e82582d120c22da40de904c87f308fc81492df058621cc04181130b3a431c764917722b643bc812821307f2152c0da909b0082177c8bc917d0d7a2ba42db88e1254e177427a916e8a972be49a1821f04e613045a643f987f24ab42a55029a5be0b0c11f887301060b4481490c506c616748b190ef22ca06f45b392f515f1152e5878c8502ea2fea1fccb0f190a05e463942c3847e020c84f83f920be01bc49992c3245a011416180a487f3427c04183f925a2419496190490a961bdc878504990e6427c825808307f24b4496185dd2092419437a829905ae4184284935a87f348b4834918b07f2176c83787bd20d9432602286d30a09427e84f871b05aa427e96f80832192427c2ce870f22ed460e31a868aa13f08fc0418873213e460c109861f25ea3002864c2d12191494637486f522ed432604192df24a208fc08991830106167486453258df21c6211fc113047d4c6e24984cea5af12f410f52ad8982087a862c59d218e084c8774bc186e604ca348c6f927fd08fe0d9887301062f040ee823f2006418c8259049209a1a4496b90688d2307dc08f8037230e) (q (ReplayFast.packedGroup 6 0x1c5c83092108ac304848e1856720d1031e4318ffb005a015c0e28087103e20ac08b9149208207dc05480c705de15822b3c1212386218c7fd90af005a48848d382a120fe015c0e280870a5a1afc8334181903a51043b3881f048e45f41e0811f0d2609e449381808ac31b84028826b05923f2c90c43e3903e4b6c4318ffb005a0c6c1c288a904c2486436686f724dd07f64318ffb215e00b491091a70242470c150907f00ae0714043881f1056091c7be82ef0622410405480cb018e4bfc2b0856703fa048c1f14121a15e4b4490c9221234e1ba44318ffb054a00b483f805720de022c40f881d254e4b843b393c70776048408f81b727d2479491384dd2492226c1be838b08760b148c9489b90c63fec0168146824341fc968921910c63fec01680572442469c152906f011620743b38597048e0ff437493c7065204848fe831b0e02438403d860325690486016805701162074998881f09ca143407892ff023e048c09083d3113617c2837c8631ff600b402b831b0a3614bc293921123fa1c0441b851121c2179c08f81b7010e2074a20906ea5a3218c7fd93b5260247f491091a727f6464c14e831b0dee00b483f805705a64b4499c808aa76b48848d388631ff64fec8c9829d005a41fc02b93b527da02329dac2d326734ce440f92a710c63fec01693b50d721b4c9f553fb86361b541669340a7f3013495653f78d9a1c929fac66d247d4fc636893848eeb1dd41bd53efa4221c4c830c53520c100161098004a0cb1b840289064a7d750948f253e580f20f9497b53e3809a1b7c1d6826ca7bb16c45bb53db91da17b29e5c6e70a4e00bc36093c08e4f0c1c39382eca76b4d0418d525180620232910c31b06823e063b2831a9d9f00ac0454585805614ee02b808a86370c6c9de891b27950c6e2c290e11f023b3c82092210a764864372831b10c63fec928805500b601748d391fd276a48442e991e50c0614cc49953b58e1220da928cf8110c63fec767904100560c6c04545859f02218c7fd8ecf208200ac18d805924a2218c7fd80591f023b3c82092210a76486418d881f254e161490893c311c24ed29eac2c5074e09b29e5cf81244214ec90c86e506361c44a1693b58d7a4794924c5db2449161640e876710c63fec02c8f811d9e410418d9221022241fc2d1858523fa469c9da853924914946928808ca78b246c9de808aa78700ac37293c1862a022a7c0d3c11f0243829e0c53b2432218c7fd852f2422149c42091fc9f033b3c82088631ff600ac18d80591f024da692880869f03218c7fd853b243214b48f2852723fa14bc908851b1f023dfc40e8767276a4f042eb85f70af24aec34d86a526d14ed629d92192442218c7fd807d00ee4ed29e0c8631ff614ec90c852723fa146c96253b5a34e4ecc83f45f78bf617dc3225003a00609829d9c32b0b2d4e760db808ca6b31b4c2a292d38096029a956c2cd0daa4a961d2826ca04b0e1c952453b863648844318ffb255a3b3c820802b0a760b4c15e91c3234e1bbc9ce851b204a41fc195827b10f24ef404385a3037e47f4870807b25a5409628d88631ff64d648fe807712564cac2f392110a5647942ee93ad204a42ba9acc8631ff614949ac539d8a760af48d388631ff63b3c820802b255a4e729d4c6cd26694e7691086ef0636218c7fd808b103a1d9c3ae827aa6571bec99545858dde00ac2c252a58d96098229dc71b254a464c29d851b10c63fec767904100564ab418d92210116207c953909d273a479284ec6cd21394a9691093a90df647f42cd92a5242114ee908853b23fa4a969529220a7531b5438a539d8a6a166c8fe53938a8a1c5a9acc11124214d5e2ac872aa6ab1bec38b534f86e20fd29a6d425267b231c413808aa58700ac04352ad90c63fec02d8057234e0d2483f5003a006051a767c1171d9e4842939c6d324c3151c38c4ecfa442042c767509b8dde016c2c2c32b01164d5c13d431ba442218c7fd831b00524ab490c933d21364104025804923ca464c14e82a70d9a469c8e183490b0a41fc870805724c249ca84dd2ad243200a400588631ff6426c8d3829d2326014402691e5215e4b0c8fe934d0b3648429a6d09b234e4b0c95291fca687153438d532b8a760ee2961d30110c63fec02d92c301114c064318ffb036e4eb487052c3903e4a9c96a92110aca176284dc34920fe168c84d91fca55b00a44318ffb0556464c028804d23ca42bc96192ad23f94b0e35f88631ff614b415691c3054a469c14c92c3288e41fc8708057036e49ce0449067a4e6207a18dc2992442218c7fd8f811efe0c6c82090672656464c99e9219054a0ab429391a723864c048fe533d85324ce628d871aa657218c7fd851b05560a7490c91a70dfa4b448fe807d25a54b464318ffb0a4a1484908926fa7464792833c8631ff64b44937921920ce464c14e82a7234e470c2c2925121c1419e14c88631ff63e047bf86d504da09ac24b932b21c2419c8d382a123860c1c99c506780f2419a99cd32b21c206cc7c08f7f072a11dc26983e108814cae4318ffb037e06dc8e183a5215d49be4318ffb05323e047bf82a5055a0aac8d391c323264b9c03e807524dd4b9e97789250d3609b41358395060e4b2423b83df051d4b464318ffb00560a647c08f7f255a47f4968907f00ae022440f882b25ce486415282ad0556) (ReplayFast.packedGroup 6 0x121ca035429912e2162a11c7030521508691a91fc97c712745f1541b8466364aa0bc5c902654e5e3d187ec97c7196c83743cfa72e2f541198be2865b0f3c109832ca81f03e410d54078722224c49f87d4a80b037494954038ef60eca9ffc27307a14fee06e8206a7e30da43d293ef84e60f4444b894d24214fb63d187a51aa94fae0b083b2a7d3250c616c8db0ce52e1e3d29227242112460d9822f04620d845c384910cb635c2248c49120de2e1a248c491093a2e1e5c38c2d046a08ac57c4c2d96b208a461653b58cd6493a9cbc22d045635c29b4d39705f94d161b482731146223419751c38986470a99cc4b70fda48dc10c53018e0a14422d5c3610b554b4e2ab88aca5a31d743f752858f464a12867c13d0401410635287129f3b48f49474f89a7624eea46fc75d18c522b63f788df0b5116ae34485aa8ba3155c2b945ab8ba2123c7ce85bb0b7a16b41ad865511ee182c82087650b563e246b58c4d115a36942ab84af219e1eb42d488df0fe116ae6af8d891a12366462184af0eba14243d680f90fe2237c2d552ad82ce133a820c4bd022245727c4c5bb0caa174424788f70c160d6c7ce874b0d4e410439a8f892445410665d90410f4a48aa937c75d1775492639a8bf6a4834a0c3ea52278f8e4896409894c9f13193c3ae904119da4c2c473d283242122b63ae8d148fd722b44a847d991ce25422e8cf9d0b7616f43ec86590fe612543f192a90dae1d2435686a50e461fac6ac86590f961ecc30585111aca1e8c2e847eb8c163e743ec84950fe619643f192a90dae16ec3a486a50d5a1ecc258835b0e4216f42888f891a1a335c69f875d05ba120c1b487a50fd53e267ce87d9092a1fcc32c87e325521b5c2dd87490d4a1ab43d984b106b61c8439187cb0b7a1eb42e88d33199634047a6848306d20b743f5cf890fd5469e3ae87f09e9b1d7468045d18a123d3433e85d10c8941d628485f28fb33e742dd91a70fb2357c69d8da10962120c1b484050f0648444a58891247a0e3c3ea87d30c4a0bcc40447d9a34e3e743ec8d6b1a8e0da4258907517ee196c249820d021a48444a684050f4a225c1e9816d25ea082c626817316f141d62418651018a41d44248205027a488630c8b78a4331eb43f6507583ce3e746b584b109060da441182dd06b634523ecc557234e3e742d6864f0e6a1f6468f9075178e03142b988d523cb48d49085075a34e1cd432785570b5a196c249907504191f6624587350c9e155c7ce85ad23ca1e0c3ec8939128248d446c8573018a2f44908c4b123fb1e943f651e589161cd432785ad0cb6124c10680bb0ae623644a087830fb1470e082915ca34f3e742dd8cd31976337c659864f232712c43d29285251d4526409893e91e323c44a85075817641d498550ef915a250a870c6df04d141ee2ae8644a0eb250446c8572a0df037410650618dae1e5c3568744a07b01341334fa182da1e641fa4f9d897216ec2de811102320d8408b836322ba3e8461d8c010e36303c83f8b8f18860314830870f1886303c7ce808516023eac24a874b207a3132830cc43181e1fcc3a58c4d0e1e40f27d0c6891f4141063ae8ca49f43045c1ad836306c2046408885bb0b7a438483f8fa120c241048374fa1a0ba41ec7d0900b20ea2f943878b9ca0eb08a487780c518b241d459350ef99222dbc83ac2ad086241d2870c3630b7a1c6a867c0f91a2942be36a8268a0ff196c94c506fa0de3eac7e980f91a1232945dd8b37018a08a480d506f892612543a580f91a1232945dd8d15018a40f639a903ca0d309a4133869b00160a4a830c0f918c5410607c870f1a013fee1148be49fa7196c1064fcb80f64b127d5c4b90862137a7d3cfcb1f5601a40338fa69f573f2c7e980651f553f2e02c805b00ba433a7c0c6d51efb010c1354927838a45fc4348000917f01cc92048a98dea09ea44dc37126892206095837a90c71b04017881f103a4b6c3b388fb04c2165c24182dd10c50c6e3368222818f031c18d83471f01218e374805b0b2e4f1c1b484ad1012222c199456180ee0e821f1c3bb117e4f1a1a7d0670119061e370854325a5048603a834e818f218c7fd9221234e031c0c3829d024201348c94187830e218c7fd907f00ae0f8c8f280310116207c95380c727a6177c91241878636218c7fd83e323ca14b490c86f70a4247f428d852b242214442f393ad21c248848d3907f00ae158440e9441229206ec10981870782470c2ecc2d3268515861f191e510c63fec29091fd0a5a48649d690e1006241fc02b936887c7177406341fd8d8200bc3748057103e207496d876711f609842cb93c706d2120c1918329104622041804121818e48848d388631ff60a7415082a52326470c9569218818f48848d388631ff641fc02b90af005a04848e182a1038a021c0c090e1018e1bd437491fd275a4862063d07f10c63fec02b9221234e42bc016812123860a840e28087103a1d9c40f92e1254e09ec9e3832306520ef42b09219018e479427183e3242214ac87794250bb2464c35c8565059207f48208567809209aa1f1c31b0dee218c7fd81c5005a045c8a4904103ee0f8c91286d127e24d0416490ef23250f8e1c48148818f42bc91091a710c63fec016907f0242470c1508057038a021c2b09219018e464c369831b0dee0f8c9f740c78da60c6c37b82c9018e))) (q (ReplayFast.packedGroup 6 0x3bdc02d93c310c6022aaa6c6932a9338bca98c33f2a61550e76a95431e5e5524aa5c9652a8355046eb554983de151ca73554392ca375c01586931c5e14ac84e88c70692209c77b805b2a7b0a7404549658d26043c717469383e207cc3498dd72a863bdc2cf859d1eea3d0c276870100e24aec2a08f65013a009c1268ed52a7a028c14f89651d4d550e3498dd72596550aaa3c1f71cb1503637e807d281955162ce8f42aa87167c7ba55418a4a14bc2958f431eca4bcc797553f8a4a14bc7a193ad1ec91a4e04080eb017616b408d417ba6823dd207dc247106a1d9c13d827901f61a4c0bd8800aa7b0264050953ba83a4aeaa9ccef7054a3d92a9bc1ef1b72374c79383ce9a5b34b499a5535845a30baa99c6bb054a1c42a98c1f303de01d40834bff98fa2e6c1158bfeaa5f0a7c041552d9eaa0a9477755118ca612343eb550fa476132a711ce2b0a46388aa33cf472a4d387e71585291c3d25c60f881f303de0f3c04e80a1004e07b40f78971135a256411d89bc92e3519c4b8822913b5519e11a9466a94307bca88950f046a5282a95ce9b0b363ab295fc07d257d22d644288b49e8f167c2ce8f46aa533b5c1558f68aa4f190c31c86310c7e389c719859b1c4554961fd8440aa47484491b9310aa433bdc73f8f431e2a3d6437a85250695547e6e5852329fa53bc6e749499292051aa8ed4fd1ba5546e1098db8aa331b3c38b55178d421a8c0134df99bf23c1474b81f7074a3922a71d4e31d2d545635786a10b721d228adc6c122b5544e29185291e45543ea8881ef14fa277c542822d2a1d54460f681ef136a26644e089b10466543e2d88e9e92cb07b40f789cd12ca08a44cd541f8e42507aa86c1f103e613ac0228026aa0b147479549899312270411489eca9ff07c40f994ff25ca5412a85d35109ed54260e28385167d541e0f881ed009a0e940ef816aaa0b00ac0188df8aa071bec38952b7a56e1d1aa80c6cf20821d229d1c6cf0b061d2435293a2a63f4c7c06542b78dfa0adaa7fc02f005637d2a61c04d29850ade15b8714a9fb372c28f8dc69e4f53f4296852f1e4d53f66e785291b8d53e636c94f8a9f70f3c75653cb80ba4f2aa7cc583011d4dc69b8827aa9ef017428654ed8db253b2a7ac3e70f6553ce1098ad4a9e307c40f78603035153be36c854329db160c28249e993d208ac541541d83e207cca0e54eb83e2119c23681ef035206c40ec83f290d321a404354e983de539e1e78ea6874314e41d054e580b206dc04354e39d36147c75154e18ad614b499a54dfa77a0002a6ec6f72745536e99e9334a9b3536402880451b7953666e380431d894ec61f293b0a86f179c1dd8059036e50daa6bc6fd0525535630083f4a9a712a426548f78cbe126c47b50658e1201f483254d182ce056c21c54cf874e09a2a66c0c50405532e33080b7015e1914230820ca993193486754c7a526011c98541a18336068401354c583ce193447254c3875a52baa60c4eb09de16322e8c6490ba152fe3c687910d6d52f690892f90ced52ee260866d0346088aa5cc4c10322087aa5bc66d03260882a5ac66d0326088aa59c4b50eba491aa58c4c1033e087a224c219060b215433b42ff860a112417f51d9897a1ff27f8d1d91fe214848f654a1931251a61198962a8cf257c1198984a65314ac2948ff6a4af477c7f3852f23c53fee23e84a924ae1322248c4a10fc50f3e7fd93291ff630ec2488619079d506e3339466a617199ca5043cfa8360f3a2b9c47d28d10f3e1e785731ada32f606f94ac8ae70f3c65e85730e6a4c2aa57c6df04dd529633394a48ae70f3c2b9930b89a235d22b9cd71197a0f3c2ab85b1261619244a088d90ae602eca56c15b11f14c2e324930aa8f71264a3d53e98c924fa498554ab804e1ac42ae54a98cb64952a53c94d0fd952960ac94a0a947037c94954a18942133aa4fc0f90eba0ccaa4ed2310fd9526e06f8208a92b194c8c9537da4221e949be4ffb98763fec30c9494a8e31964a3852458eba49143f8549986b63402a4ad495292f124c10554959b2608b45f254938c964a3aa48c5cd0265523e24a87f31f55523624a92a8a8eb12dc3d69474a917123c21a84dea91301d41475487818a0c02a42c2dd04e60cbaa41c7830f8d520634a893307e551fe25b87eea8fb0dfc411547b82b2081aa3cc6db04d5500e09a9402a8e31fcc954537f8f4a0da49bf87ec9ff730eca388ffb16d151de3e392250fd951d60bf87f1246e086aa38c491187651c4249865b099e51d43f985df0fc551d694d8ccb1b12365c39a864f1b2e122c25b87d7127248d43f687a328e7182c6c750e98f4a43a2a38cd9304622da2a37c88f0665228e03c828e88af1b6c134432d895e07a422b88a3112e2234196488f90ba223a443c887102e0812a36c26928d71b7c36d87e6a537037c94d546985ba0c02a33c4a125515196327930aa8c711341c8545f88fa1cd492d54598cd21a2aa2bc4c9115e515691a93968923124461d545385124e2aa28c4ab0991513e3d1944d89561fb2a25c8f10be112461b084911ae5512608780b8a88b12dc9cb40d981b203440134491845612445f2543f86e20ecaa1ac6350b2512462488be3286950f645884c8a86b08cca1a526b890249ac3ea5435a57a2d9aa18d2590fad50be4869210a6f71eb41e9937b0fd94fee24e93faa80f) (q (ReplayFast.packedGroup 6 0x1b3c3a44aff8c8618c42c781ef079e0ca40da81250e362bfa092c1b503da07bc6ff81251c4d2bfe0f78e1f04262bfc2da8afa939f1b3c9aa43299c92394428e85291c9a3954367931c82f7025c01f80410086011414c86430c6204641b0858f02f61a6c3a283290fb623dc221432988be11b49ae417b812e0104021829908be11b40bd86d726b905ee22f846d0e8a4d740088013297e110a04bc2990c8618c408c817b021e025c05281131042273c2a4858f17fa1d241ab8299014a50741498dd70a7e5074052851b27220ca430b89709baf13b49c895271e8e154c0be808297fb07c40f99516939f0d8426e88630a924cba431c45f0c621d2c3a486d70fc520860f881f30d5e1ac40134329aa563a7a04bc07100de043c0bd81190532190c31c86310c7e07bc04b871b0652020c7658e891da2148c1e7432983de05f40fc83cf1c4607ec2ce8f3e83f70a7c2918eea83f33a3414f8ea282fb3bbc14f8f5482f70a64053412583ee53ca053c31328f101fe03f817b1eb205f40538f2f024a3b54366803d00fe146c83381f91e8601740538f2f024a3b5401e807f0a3605ec7ac808b054e0aac78a85d91ec907e603f817b0a723d62092c17b1eb201fc092854d1ec904960bd8f5900fe04940bec54f1bad049603f817b1eb2049429c8f42824b1c3409282992a720ab478a95071cb205f47ba85a32a91079636f93d482fb029c79790270e060d0403c8291281239fc1dd80c7023e06dc9e74125814e3cbc35f80a71e5e01fc28d805d00624d32053c17b1eb2150c03fc17b1eb205f40058bfd1e5e53a47bf8ef700fe38bc03b806b00e63d0c6eb8e7f0a4e3d949ac85dd0bb6381472c8f79014e00ac08f81b71daa0a7407dc6cb0716400a03fcf7f1dee53a45fe8f2f02fa0154005817b1eb201fc73f806d00f6375c7a185271eca4d642ee85db1c0a00ac05385d910c5029e2ee86d308be11b4164826d0bb20eca03fcbfd1e5e05f4005817b1eb201fc4108dd7005e00ac76a8e050dc2029a03fc17b1eb2045c0be8055024a0a6404a8dd71d4e06ec043881d28823dfc0b680eb00fe3bdc5fe8f2f1c0a02a407d832b1eea1c0428885e72772047c2ee8e58824b05ec7ac81250232375a092cf7f02da05f4075808100fe2ff47978125246654e2092cf7f1dee091c5fe8f2f02fa01540bd8f5903ca117c0f6863103de045c7538e050376084c0548087139e2dec40f881d03f207dc0fd92ff01f6396409283290646178c41187e712721f5c6014f7fa9d22ff4797817d00fa01bc7a18dd70a4e3d9436986fd057a49825fec1ef29ce05f4005801b02f63d64233846d1042375c29685211eca3d0c37d935300f617649268f1507e23de43df87131efe1a7c96649658daa0b2438b482182f604647ac4537905a20820bec96502fa3d940bd8f5903e207cc0f781190222375c7538e2f29fe0f3c02b85270a5a3d0c79792e51daa1b04155953b009e39640e08087103e4b6c130838b0a6d25960bd81171eb107f6925932682fb05ec7ac81ef25aa04647a18dd702fa07f415e8ef702f63d6496a8f4303de3a9c1e78965128e375a4b2c06902f63d640f881f329fe148479785dd0bb24b94431ced5053a396478a81c5010e207c96d90250a6f176c7bc41fd82f64d0c7ac417da6b23cbc29094e682f7218c7179545219205ec702804b02fa14dc038953a82fb05ec70290c9009613ac4318e2f02fa3b540f28dd7005e015c4b28bfd26a63bdcaa0808b03fa4bcc7b2496590c625929a9c1f103e6093c03e8026a193218c717954502fa3b5479786cd007a218c717817b1c0a044c6eb852b00ae4d345fec17d1daa0a741558ef7281a3d92349c6cd007a0d2e9a9932682fb05ec70285ad0c8607c40f6863103e601240be834b1e861a4c73f80730b3a38ba349c34b0d2605ec702816d10c6044c03f486382f6042c702434b80f601c46eb805502f638142d688631cfe2ff43498ef705923d94374834b058a3c525fec6931dee2ff402a90c91bae1494297852b2a7e3d0c7b28f2f1cfe01dc2ee8e2f1cb200b49e18299059a53940c08f14a7871b5498e50c997fa146c0bd8e05009201c47a185230a3a3d9479782cf22c603848644bfd82f63814024824d03e207cc972802709da3cbc28e8f428d271a4c03a807d12cb551471748638622012432181ed0c6207cc0748b4d0b191a4e0bd8e0503e601240f685ad0c62190c0f8817da5ca163418880e882f71a4c717954b02f654c477b417b92ca375c02d827110c61a4c717817d05320a84a9c8f150daa2ff403b8f430b3605ea5fec86327f2396436a89651bae00ac0f881f325ca3cbc2b28ea703ee0704044881f254e20ac9e980cd1ef20bbca67417d90c609344b28dd70d2638bc2d686430c6202ec2c981f103da07cc9e18f6502fa4b941648f2f0aca28145cb8027009a551c753417d8056016c045881d26621d9c40f8271048e190c31880bb0b2607b40f7807700e63d0c73f952109ca1bd4466850d059a05fc0be8bfd16f602fc97f53c392ca375c015805b011620749988767103e4b84953827110c61a4c71785ad0c8618c405d859303e2117c0f981ef0dd223849e38f2f25ca0a5403b80731e8639fca90850d2a0e176c30d817f02f205f472c8f790fce2c0c3c1814690c725946eb802b0d26079476a95431eca14bc15586c12a9a) (ReplayFast.packedGroup 6 0x507401f84d92a62046c27c804b0aa9001618e803f09b254c439f8357000a1a94a0e874901b6046a002c35b053200fc26c831d2a62117c236800502361ff43fb87db09f218743088443256a4eac1db44f9807e21ec27c4005807e136418e9531049e07c40f9800509d6009c025811a800b00fc26c824f063a07c40f98005004e13b42aa84f8800b00fc26c829925ee0eec9f283570642409c18e953108be18c401488c50e961f8c2ef84f90a36155495a85e710c637fc7138e3d00b2022440e9441000a061408f8e1090c7373c6d6859f1bb51cfe18e803f05321a6c34e86d90d9e1b6c5fe88c509b20a4c39f835710c513666f884d91ba52316321863101b6163a39fc35b09f215543fe8611256913e6a9b8e3f1bfd0c7614c84f91c320c742a685b90b7a1cfc6f888c50d361a74149835b06ae1ff443148c59c320a6418e854d09f21cfc6f8803f0b7a16e42a1811708be18c4462835706c20a4c352941d0e8a014c2ef87fd0fc5231670c8299063a153427c873f1be200fc12785bd0b72150c08b81f108be18c40f995150e921d2c01386a500a6177c14987e306b61ff239fc31d0b7a16e429c854d09f2044414c845f0c621b6c189808f0e961cfca6793670fc51cfe46282ad0e7d231678489c11e310c7670c84f9022e0a6457f86db014e0c4c026934305320c7475182a5055a3a3474988c5299e3ad43de8eb0863b0a6413481f303e24b940f681ef079e021418e82a5055a14b42938ee71e0a37e4791945d085a2baa18ec1ef079e07cc0f892e5053218c431f8f2b0a423cfc18e8f11299e179257fce1909f2044414c8e131be237fc81395291c4638ac9e885a315fd38fe0f783cf1c7e0aac2968ec49c7f07bc1e78df11e564f442908afe9c2713e414c8e129c3313e414c800b014e53bc70c8e3f1c2717647094e3f83de37c46ff807d079e2bfc29085271e55386627c82990016029c088854d0a7237c457f8e2f2a52168c71582ab1c3138be38183412721389e73d82ab1cd12bfe79f82ab1d9113e6088803f1b5a2bfc6e98e270a7216e46e58e2f1b7a0a7c6df8e3f068213e271fc03f1b96168c6ed8703272138be01f86db0626023c27c4e27807e2bfc6e98db91c4707bc70fc70f079d2bfe14c9342834f069c57f4e1392e2381670282a705423af2702cee3053a3b026ffce8905563a8a194c32905561cfa6facf1105563b0204bc2ad012d37c66f88ef3053a3b426f8c2a505563af257fcf11054a3b8a4f6cdad09f3168c6ed44d99b7e0a7c6de431d8532119c23683fd055a0a84779870928ba01f441b94d50a2d07e679f85211e55069e15682a11de5049615482ad1b79025e6e982a71da100fe14c81ef024a025c18e81f9079e069c127806f2a1a25c401f87090232136201fc299007e069c03781f9024a07bc1e78971259613e497b89ed0e1e1cfa26cc4d90552544c04144d989b23d524f6c06f08ce11b44f649718dfa54620d3c1f9063a0a6404b803f02fa1c6c0d341f9863a0a6404b803f03f205f42a981a683f32bfc18e8299012e07e4092473f9c563cfc2d18f688653190c31c86310c7e3b2c70c85a31dad07e696582992a6225c4037851b03f2153c2a98611023a519c1548f54863b049401f829903de0ca49658f190e7e0c741e78aff1e1204642cd8f0c95ff13b404e9352863b01bc127950d08ce11b418e945d13db4ac430194d49383168c70d497180de0d6c04e941d05251cfe96586cf0dfa0d2438b8e1b0aa215047a38f0c865300fc194810f1c350ca601f8299012e05f478886cf02320ca42a988a086533c342cf8f18863b3c44784851f1e09098e36d831d04d507e60f6897103f207ee0fd822b046627020fdc9b1045a2a120fcc1ed03de05ee4ef8999047227b2092c17b024a4ff47464125807e3a4c14c829b0249069e768829b1de505f60be82a905463af20becec1053e3b8a0bdc03f05323a4c75182a9024900fe0f0803e824b025c744403f807e0a640f881ef012e0494734806d0352069c1f281131d7a37d4a218ed10232020ca7885e70c8618e4318863f1d96148c03488cf26323b12092c125007e0a64035806f00e201b47098e6b1cea0a7c73d823f0b463a02092c125053200fc32186310226510c0bd81f904c60f9419488cf02fa153c308858f0a3602744108bfd0e920d84a50897082fb07bc1e7811902fa07ec26cd5051e7d0ca601f8299024a510c0bd94f104c70a6431c863f1cf60a7c73588c509b218220fcc29903e218e431f81ef034e39ec14f8e6b118a5174304417b83e207bc0d48e7b053e39ac958824f2a1a39c49658e8103de39d428f83cf03f213e40bd41f9813a50720bdc5a31c25049614c8097007e07c40f78e6500da069c1f28e89288607e204bc043014d00fe14c809700520114021803f008205ec34e86a50e422bfc177873f0e7a04946f88e891d2e1b3408c8e9f0aca0ca4131886f25ba4ea4470851b0e2e3a8a194ce3f06fa0e2c8308eb0824b0464005803f008201140f7809d079e043c95d952706523d1c0924aff812e0a646ff8119007e010402180451c0a02740878afe9bff025c01f8041008a046432186310b1e1d2c31f8eb90fb617920bdc097053205ec32180450c6200fc02081190b1e010c22f846d1bfe218a702c64308be18e4318846d0b1e1a2c6ffc4dd0e96110c3ed83b69baf))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc95392db147e274c3a4431d9b9e00a418e8dca80c701a40318dbf2a6236b218ec1f303de166c2ce8ddb1b5a0d1c0834029834e00a43808ddb08ce1c146f187091b7e11c4236807700f636b41a88db507f60cac1e68cec8053069c38287091bfe069ca0e80290e02119c3828de30e1236fc352869b0e42374c002807f08da36d41fd93c910ea4a9c96d89d30e92157c18e8dad0222373c99085031b8d0c766df83cd1bb611c423381ef01d60cac1a88e18834f1c846e98df91bb60ca428d88211b8e3c9ca8e84e3077236b441b8db5034e36f4122803d0c7e161c28b8601063a378a2c3c05f0e42374c372800500fe07b40f9800b00fa177c6df8db10656047c13d887525b64bfc4e980a91b52161c074463f8e42374c6ef863f0f86370a31fcddf1042371c0d38dbd007a0ca428d87211ba63c9ca8e83b91b5a20dc6da805f0d7e37e46ed86e5000a07c40f6863f03be209448c816a904b13b41be816904c24d4c4338dbf0ece209248cc00b123118fe318863f0bc9069e41086310c7e36e40d395070bc9069e6dc83290e422084a8e8dd31e4e20dc6da851b077236b46fc8ddb08e2119c23681ef1b86069c1598dbf06a20fc41958e1a834f01fc18986db08be11b40d383b304d136e603f83130db60ca439088212a3a374c79388371b6a146c6fc8ddb0dca0014233846d298636c46dc85170bce18047088dc307ea4d6c6df82b328b9384616294ce863b1c846e9831d00fd36e61948721104254746e98f27106e36d428d83b91b5a37e46ed847108ce11b4005807d03ca36fc1a88dc307e20cac1e08cec90431c846e988210d7a36e218ec7c11bce0c746e14821904236e62ed8dde90430ca428d807f10f636a4279845f08da1dec41094d9009e01446d8803f876e0e2c0f6803f178d246628b87bd1c2120863bd83290a3601fc43d8da909d61c846e98df91bb61b94002845f08da547c2ee8db10066208418981251192238e16283b2904336c49a98dbf0ef607c422f846d03e636f41db838b14ba0984013886700aa01dc3b38e4c86531c846e98df91bb61b94002807f03e207b40f981ef1c26373c7178e3f1bbe1af4388891712324b6c47183291b8e13ac36c8e491b7a39447118027104227bc4e187491c4e08b46dc4e518dca1c4448a8767001601542cd8dcb26a601dc6df8e4d904a36b2724c7211ba600143728711122a1d9c03f81f103e6049497282c50566370c6df859b22fa372c03d8db486531c846e980050dca174c6d4810b065138fe3908dd31bb61b946e78e2f000a176c6e385d3285a36a448b92a71c9238fc6de4e4983da07cca6180491b6203a401d855f264138fe3908dd30d7e1c92717c7211ba6001403f831313a6456c6de4e278abe16da709cdf91c26376a711c029009e09841c58db0947f160c51f4e1383de36e41e785390222389a6ffc60329d524463de89111bbd28fe6e3855f0b0e218c01b8da893a71c846e9800500fe0bbc18c83131b5236f401a88fa8e4301fc7178a3f1b7a1bdc7098dcb1c4636fc03486cf000a4e441908347115236b443a859d25b6373c39082ef06a637fc9c98dc68e43384c6e58e2f00fe1bdc9c883471b5a16746e780051c4636fc0348321115221d451f8dbd0e421b3c9d18dc7270a274a71ec073020d38be7178ddb1c26372c2cd81111b9d38be6ed8e131c4f372c2d18dac9c474ff403f4e1b87823866a8d8c129c2701fc367853d2a05375e1158d78947f0b2411f49d3807a4a9c96d93a91bfe157c1778dd6934328fc4e9822d134137c63668df09c2318046f14df1807a37c2702c6f500d21d9c9b84097812e1d1a6ffc03d0d9a4c9a6fcd2c700fd37d600d936e9be34cd494b932697fb23140e293bf10dd2bfe11c823315a927061168ae0924f1b3449348c58d9a45fa160c2c12639218e35f9334907714c4a7644f9a5661f5a131c04904c50c763ed82b789ba1fda0d3c04d014d049602880a6812f1f6c6f34005800a01fa01fc1f71b71001601f82990c8618c418e8005012e1b6c0538313009201442c784f9034e54c409241a7834e374c6df82a31b85049618e80970532029c0058005007e409c092886310760adc78682ad1ea920ee78c82ad1ed10ade2cf8e2b055a386a092c6db056d025e002803f053220ec04b8dc3024a23146e94097853200fc002883b012e23146fa4097853200fc002883b012e231636793de907738146de8dbf0536370a194c59f1b59001614c80050016029c18e803f06520c641b0883b0d9e502c38d87150dfa2314233846d0ffa046c30e80732a4920ee19483190532001400580a7063a00fc39f84d886530a64002800b014e0c7401f883b09b201f403a8e2f0652519c6e7483b90760a64002800b014e0c7401f864308e2119c31886cf047e1c6c38a85470dfa163c085835106ca1374462cde71dbe0a74780483b8532001400580a7063a00fc0f681f301d21cfc26c86cf09f11cfe03a811a800b0c7401f829903e2117c233863108da07cc39f8005014e0c4c02492e5299e231427c87490e961a9439087e309ba046ca98883b25764ad430a86030c02549241dc1ef0aaa54dca96883b0a4a166ca7d483b9e7e0a9477544f99076375a002c73f063a00fc14c81f303de001438d87150a8e1a94a0e88c50e920d5c18c81070235001618e803f053213640028293257e) (ReplayFast.packedGroup 6 0x85a6a6c6d10f2d3476a558d1d08263532a55c401080e349aa50c04922f14d569aa910e9ac71e946b153a5a74a22baa38c47d05f9238e47183b6a8df1b041305467893628b43f354538d4e4732a21c4b7042d50d624d87930cbe1f9aa0ec4b70431503632e85950c76179238ec4ab0e392d7e5af940c9e5712647955413a772010c1d74f2b82b2159ca3d4b5f9e562d7a2b8c57121de5192a06cf2b1a99502e39a8d9ca81318842f85403894a131a9fec84510b14f9636b874684cb09941da53b9875e4ee413553d58db61d1a9e9c7cf28254b8e0cf8199004d0f2e2588db90796085a7d9c65d25c53ec67de8fb3053e3ec29e7c77d10054f2e47885eca78711f426653bf90b221140e54aa995522ab40134567a772159c1d74f79896e48e491a8f78a7730ebc36f83b2a76713041f953ab80f606b2740c3711d0128b61d886db14594ea64a8885d10494e9691a8db8909f213c180481b896a206a9d1c4ab09994e4e4249391a46a4b4625a92d0a7170b7417d5385a4b2201a9b8c5631c314dbe25e923ea6cf19b40d18226a5ab1c143d94fd58e0e1eca7e8d2d507e93f1e7e88fc705523f52959d2b31f6a43ec152910ea6bb1ff447b52a98ffa4aa2867c05b278d2d4e8678b5318f94d5614f90faa6a70654a2953438d521abc3af532f897a137a5a9c40f084a2d4a7bfc79902da3dfa98cc48d24b9358e3d18d629fd3147c7f4530786e20fc27b2c48d0ca63d9297fc22300e648fa97bc49702c6038c10352ef927248d470d515b8eba453a7ebd15b1fad39ae3308e6aa5cf3c847b982a91dc14b56383807505254b0637c87b2a5674acc15182a11f794ace88082ad1f654ac625a9396a55b1fd426f51a790ba25448d35297855243aa930cdb51295497e03681ac96bf10445af4e899d12251292dc367076d492e261925e9d7b198475e5219895647f626691e5915e48d4968517f8c9e15a43eb515b9f9e0a7c7fb50f1894a102426550cfa19e107c2048c78a19f2d4c2038b14a1930dcc09483aea13b12043ea47b58f6a3aea837c47f08fa2ea2833c40b088a22bc91a84ab23f941860b083b4829312ac2058148a09b5274265504b8e5a0c02801c7fd22313e86232831e9f0312ac0a4c4cb23ca22ba0a2c1d90445000e0a4800302893dfe6dc9237042d3de66dc8fa1042d3dd621084449e0b094c7824f658fae4a1c2cb4ef78c5250d2402c18f1009039e0738ef69eb30624a0b4f55a47a1f5a7a3c255075d213e442884e9e8701e41494f3fa5461ce2797c15102c6009a795c42308162d4a793d26d09993c8e25484232a1e209278cc4a70952306a78ac1a104453c4605d85728b3348e4987445d88d6117423885989e1b05340134779844604c40d6437586ea1de2516c3b1076601341354a29945228b435b4f0995922b3435b4f0586e6009a780d30f096651ba77bc665041d3bbe2ac855b05d93bae89b8083053e43fa773d04f209a0a7c82b4599a4f2166423b4ee38092458a76fd26d088939a673483b69daf24844354ed5aa1e4c42768d52f23412c3e24b8395161d3b2e00e81ac9d9301bc1474ec588a60cba05ac0b505d93b061ca84769d7b059c1074dbf8cc236fa758c81909953a9e25482189d1320642664e81898211da73fc8850ae539ee21184ca9ceb130c1a84ae380922b8a6fcc4991bf139c60bf8216929320644a44e6b892e059c073820e9cd311ac18f418180ca060215ac2b525cd399637495329cb307b4a654e5589de52aa2e9c5290ba500fe365803e8ba316c42e84e51846e5322726c02d29c9018e03194fc9c9312148674e3f85564f2a717c05b2765389e01a909c9c4704bc82548a789d2229a452c4e91149170e27485c29b9712246e54e1b896248622cbc48d0b2d386601e93a892e30af44b848a980d222a2709c6df299d384601d93d29bff12748374df98cc24ab20ffc60503fd378e16292ee9bbf13b49d2490780ce241a6edc4bd22b90e76240925a82570e740954b4d80a22d326e9c49528e112463338490859f0b3c7c0493380fa24ca464c0511191373e25e94b49b971944a664dc78ca2132c93694cc9b87193424282370cee4a84a644dbf899e083405792b89b7b20649754db9896e1fb26dac48d0ca6212c91e82012806201a6d8c49b02c21e4c1d94dad85024e2a6d4c4ab0f4652744a44a3f81ba51ea4f6c17f0be2203c310830493a7193433b49498846111248cd307042d244624c820a906f02a40198948904b05d410b48218cee1f9697c87ec8eeb188425587a328961fb2390c19109820fc231fd23f079d165e32982028b13199410645878e861f92236c7b51ec5117e3ae8cfc87af010c16380a687ab15ec2c4864486530f5c22683d4852f0a5c111412b82561dd218ec05b0b2d073e0368129039e06b20d3c7db012f1a243fa40638a4e14b4791404ba5820d6497b403f87160982014c0290e42374c03f803f0016547c0d386a50d361b8c02586bd1bbe38bc04b404b80521c846e9807f007e002ca8f81a70d52001402583291b9e39446ed86ff1bc624446f3404b8dc643c201fc0291b96069c3908dd303e2117c23681f3283a018ca7e851f25ca012c02794d91b5236c42ed803f1bbd018e0d3831d0052372c03186e3000a0ca443a88cb0a1a161c08889ec8b0f1c0c37f8dbf1bc61ea44664329834e1a9434d87211ba6)) (q (ReplayFast.packedGroup 6 0x14847744a6f8f4629ba960c7cd258157aeaf58f1f2bdb1f0c7c755eb8f82573a619cf6117b71f047874b8d8f823c1a49ec9c1127a2e34117822917b52e366198235171957a679087c11f29579e3018fcaabcb579429185291e49579679e851f1e51578eadf8e8eabc31ecc77f55df9e1601a477255dd8c7e3a3aaedc7010ed1576637f8768abaf1f3c3e6824d09d61b8435b55d58f7e3db2ae9c7c31df9574637386e91dd9573e3de8f1cab9b3d0479685211ba934b635f86bd1e6916de2b186c51a5a16daad1c4952b45572e2498206ab931c7c17c8738ab8f197498ad3150bc943ae7d882ab054a43aa8d3c4b5234e4c3aae2c4ab2b87192cacf55c189524c22adfc223079d500e2059402ab7b19ac25e8222ab7700c43629424a9430e9ca50545b80da0104a2d55b987762332859c385070e42caadbc0df0b2156d61648ee2aa7b00bca9e55b386222d32771c3111dc54d8e37a9362ab631bb440155af929648f4a88549d895652749d155ad8cba1652a9fd53f289956ae941944caa3b54746a155a989263472ad3cb6f164e03145755563891e558c26f4215897a0852ad2c173095e0c12ad1c7f30fc556863298673253e201aa75c36929d50cd619a8444ab3f120433b88211202242c91e8819213a1efc265559d86e210b49f5559b92624272accc4cb0aee19eaacbc3ff0991565633787fcab2719ec2bb94ce8e3b1e8c23d871d299d564623d841728ad4d5e39d93568f1f1d043c787e6ab1f19bcac6c7fd0b0d562e2428200a9af01d4a6b421b896e086aac4c7a30be5561e25a8820aae708bcab9558589264cba7acc14f1eb100fe01c803e9ca312147285345895a4d129bfc4b126fd13ee03984fa93db1ea44f6548180f65202ac1c4b119cd247623f891cab0356044cc823712c55606116823112b9317625584b518b94bee97d8676aadf180cab7557f8462277aabec48b0fa9466e244820293b7466c4ed4f5589023d52abdc015001603a2419c24f106555e63d883f6aaef372c65b491d923a080a0c6c14d031955d62ed83b2a50f4a1ca32557389522092ab8c079271155be03d8516aadb1c2435b556b8fae48f4255943caad318ec3168c0998121792ab3c49b0fcd54fea9f89508fcb1f9433c556588c648faab1c46308b20ec2ab0c4ab2611557e33d8577088955762b59018aab7199c3f344ff8aaa13ac27f86b69d7b12ac97e4be78c9619345f345c989323af21b9c5c906e53a060f78e80aab33cbc267555789e21acc35487b30c11555623f8202a74712049d1418d8b9a0632aa9c6d10daa0ec2aa8d23b2785553e3d28bce9b8f12246e3554d893652fc3f3554b9f92534aaa4c4b306090a5e3839381052d302614a83b4970b30246e58b84984b036c013437386e630927bec6db1ef906361b9818caa8f12a426655358c9619343248beea6ab4d548764aff95fe08cc11c8b7a93b7276c11689aca33708cc11c899495ff2bfc5fc4f0d808e3c328afd15f2a6a2f5a8afc23304722e2257fc22d1729270657f89c115fe2bdc11b8b8495ff08ec57f49c1846227027ecc15d00a53f362b58cc69f9311fc23e848117590c1618282169d830e7c7604fc79f9a3f647e4829f05563f1a7eccfcd055a0a8c7e34fc99f920a948ac4fcd9f9a3f6414d82a71f8d3f668cd829d1fb13f368b3915f05423f32aa2c07300ea4c1aaa1c64b0c923112aa0c64b0c9235f2a9fc8db0cf13a262408e892139162606f858890ab12a433c8855043154eea878218aa7312cc22455378816301aa99c4a725d64f0c60853ff895a4ffaa98c4a908913b2e00a8ecaaa5f19846ff526d9b9649b49e154578956515a76ac22f1da95026a04928eaa5b0b74197552b969a115c9cf8590a9cf18c4a738004aa5305d49df8824aa4f0da49d45525a73e40f410352d98dbe1e5a3b9c7730f2e1a6c96c4bfd80622ff268ec661041931e668e8c7918da0ffc63e50a181c6055c1035099a142428c14f9098aa43220c17d542986d212bca144ec584e6103c76293feaa3f0a3c764807903c54ff60f381e917194fc607594b8a3cb479426440e58cca055c0725243921a386a912d25912753c5691287c88663490c1984401880212d49f842158cda3c52073c49d01cd07260e493fd0429547664c825719b5532e24182f1070e0dfca6547e1a1c2115c3f0551ba0264e7c876551988f60e42a8bc8af278503960728208aa2711ec26654c989021f5aa30d1cd239651843b994c88eef1c143bb53a985ba120c4044f7f896e4ea49cb4dad897e0a0425b8dad1efe0fca3e9d23d0fa65436441880907060bf2a05cda72816336a2c3c49f0b0d3b7e20a8edf1c9149fe242927eaa0f1b6c3a255058a06014a76ac4b71da949de2559276aa071aac358875ea9ff11eca6754fd88fe133238ec71d115d53ee20a891d1c9153ce92e88b0a9e31d7468854ed877a0cbaa75c17926f50cd619a88aea99f12aca6754e9887a400aa73c72d29191dfe3bf87850d31539637d86b6a6cf13049b3438187020beaa6cc28124f549fe93f88b1299f105c265525d891a49729bdc4b126f5533609c81411019532e45589450fa54ade36b92b69fa352e40c88fd10e410cd691c941c86630cd42278330a50b4a14938525d909648f492e8389100d39c62578e70a9931a6c3cb54ab85564702824c051209150a60bf83d32852) (q (ReplayFast.packedGroup 6 0x21d43a9890ea95f4b64234846f27a20feaa00c51b10823c4c1a7846908de39f40df93f31dea0fc415083c116164b547b787a30c1e31da9f9d45d29aa24ca759ceb30f863a529ecd5bf1d494f567898f072516391a9e6c031024d4f163e787cd09da55b29b2c5dd2ae90d3e159834ea303181477fc7cd23010d3e162834e9dfb0e6477e92d90f7a3bfa96cc7cd1f154b563e692d4a313147c70850cf873237827c5c7050c021ec244fc6bf0a5a506243bc7bd018d1c2e3de8f4e8c0f1ef47c544278f9e576a1ccc7cd0f960e621d6c7cd0f963d3c3de8f4b07330e9c96c434f85920d3c38583990f9e1f341268427075a13b435b86df1eda21dc30387b090ef1efc7b743ad85920d3c21395d71dea0b1c14c8f412b9a0eb441fc7cd0f621ecc2f383bb11c5109e41f834f05923bd402d870b07320a6437183ad0e0a1bfc30286a707764f1c43c93bd084e380c01582c70532022c04395cd038a57e2213cf6b1e82042c2d18e2c875b0d3c1648ef5107e1c2c14c8f6f07864dcc43b889f05321f343e587bf1ee63db43fb92d9075a13141be8e57038a109a739c7a31f2924563d188e3a3124d8a41fc34f058e0b246ea43e38f9e1f3427694e4869f1c2c1cc82c711c60d3c6e08dc9058e0f8c6e6860326ca1f3473943e38dd20b1c14c851f285a147c03487c11bca1ba448a8767266209ec9e3850d06420eec2f393d91bba168c2cd8daf022237421a7c8e30e160e6414c87cd0f9609343e087c3107e1b7c96c83ad07c60d3c7d3852d283222f44638767104e4f1430286a70f620eec3718705219e3bb29e2ceff1cc2016c9cec1c51ced3e9e3e7864108ea18dc3178f371e4a13b43bb43e38d7e1aec9288f30869f149c02e82990732238c38587c10f8620fc3e687cb25b20eb41f18e451dd200b40e2834e87c7149c02e82991cbe0f8a7c7c63f1d310f8e37395e91e76398c30283e30d4d397e3e58e1d86c61fda41fc7cd0f963e3c7c98605107e1ec47c387051e96166c04b8f5e91c71c2c47185db2ba5238e9ce8e1d2bae1c2c7d386ff0bb60a64230846f0bba238c464831306224f149e493cd0366166c72f53cd8a4e017404693bd12361f0c7328f7aa79300ac0168deea78b1f0c7c34e5f8a4e1f0c7af8e5f0a8607145b44fa78e161f047d3539d8e16176c16387c31bc14d963e08de49e3b1f040634e1d87324e7438587c30bb63d2a385c39926ca3c1c3858f0b1e3a387478f539d80f6180c29992c49c3b575c37d92cd1e251c2e38582c91e251c2e9b28f072bae1b8c1638dc51dca016c14c85270e163c3c9ce891b277a167470e810b1d9e37da9cece6527391c2e29387cf0f964f14732870b1e2d4f1602d89150ece09ec19087651e36168c0888e1ca7831f2c04b53659dca4d9478582c91e261afc1638dc50a421bd4018805b05324f029b2c7cf0f9a093427693651e261b54a7253659dca0e641638dc51e3a3c7c37982990a5a4d94a16539da4a23c5a9b2c52d0062016c9e24f1d8f9a181c739c7050f610e6616382990f9a11a423783f105920e646e28ee51e2639bc3748e731e3e4d9478e8f07285a4e7496a8f0aa73b1ba402d891512361d9c99893bd119a14340bc8e769e3b0b1c6e282c91e264d94374805b05321f3c32084750c6e18bc12684eb0dc21ddc7858f1d122a246c3b39331277a2334286817900013c761638dc505923c4c9b28299273a176c78e539d8dd21af438853658a5a149c7838f0b0e0a575a739c2c707323714772805b1cde0b24789829908c211bc9e48879277a39cc9b2852d1e0e1774aba88c8a6cb1ef478e94c31c8e00b49ce4e7385920e647898ee5053239bc9e48875254e0b1c6e2831306223c5c6fb8e731e0e4b362ed95ce9ce700ac35d94e087bb15ac99a439985920b1c14c83991ce64b3477a8e7d00b61bcc9b981bf10f24ef49b28f2d0062023428d95cd279a0df41ee835f295e57521eec00b009a395c1ee935aa79b4dcc43b889f07861f2c21384c50fee3dca9b2c2c90f7e176c7b652cd8f820e62928c7cf0f961c2a742c7cf26c939ce16482c70f823752385c31327a90e66164846f08d20fc416382990f9a1c2c1cc92d51bc90e663e6839925aa3bfa1ccc05b1ce61c147b78e85073206fc43c93bd1cee3cdc7d3c5db2bd939de29692509ce713b43e787cd049a1adc36f8e73259a57b2739c7cd259a3dba385c2c908de11a41f882c705321f3438595d71ce657c4af795cd0f7657442f38e771d07149c2968f249cef0b1cafb8dcc9ce73e9c3e68e730f663792739ce831cee39ca741c7cd0f663a1273bc3c1037e39dc47e83991e8139de3e6887710f24e9c9de93cd011a179c01887bb1e6d39ce3e695e08e170b1c7d382c908de11a41f882990dc61c2c77a8dc11cda3bb477f85271ce6207499893f29ce706fc29380008e170b1c16482990e161bfc7b78de51d0a3d3c2938399037e537c43c470b858e3e9c164846f08d20fc438595fb078236dc73e86a71cee149c37185e70a1a232c95387c31d06176ca008e72abf71b8c16482c705324f1c43b8879274e4ef446886a70bce57ec7a08e771b9a4d6c0df8e4f279a14b42ee8f24abf70b1c14c850d2bee149c73e95cd26b657e62ee8e56abef0b1c14c8dd51b6e147c9ad8dc90bba36caafac7a319d557ce79d85211bd157c66f28f4f0a423cdaaf7cdc11dda) (ReplayFast.packedGroup 6 0x1f3c3e595069ca70d3c36a8ae3069e029c7034db39bee38343e18e029a5b069c7298e6101b203341a7862f0c7a179436f8db31a5a395a730c34f0ac6159472d82631bdd36ce641860d191a1a443d18e609a5b1b9c69685d31bdd34b61a78ae299271be441f43e7822a08320d3d4e1034e0f9c9e087c31e412e5e066834f0c6e11a475d8de92b9e56fa3e2c0cd069e18dc23495d283ff18bc31e85e4834f0f9ca728e83019a0d3c234846f03fe3cb47898f6d1ede4f8c72b803b034e3d9c3629425117a4cc43e28b971dea0a849b18dd50bce39b25cbc6df0f9a03343e7824d0e0e3bfc6d986b70c1e18340e289788f8b07fc7418f6d0f961b7ca7281a71ece0d3c9f18f2d0c8211843178ae31c061654107856b19262e5c3e29149100d069e0d38f7283ff07fc35f86bb1a5a3cc40d38f3a9c8b071404641ff87ce03341a7863708d239149f181ff27823cec7908e630076509446388271cde37a42a795cf1e3f56fc75d4e6f80ba4e720ffc34f27c61b9c1f394e5019a36dc78f8f071c8e00eca1288bd266246240ff8eff1cde179c033850ca3131b9c28380cd069e11a423795df1dca143415285e71b8a39b635395cf07e136de066834f0c6e11a415682a31b6637042a795cf2bc536ce1a793e30dbe03343e787cd049a04646f28db303fe1c1c77f8db70d6e183430781b912f10f9e1cc83e71c8b4f047c943e7a9ca0f9c3dbd3c11f291ae63e6870729e90f9e74180cd0f9e1f349e086b92baa1b9c8c487b10f66179c30283bb07ce391403495db26c61d8446983210f6d39167748e451cda38440339316a3134f043838f030dfe0e640668e8327821ae4aea95db07761a9c2f3918926c5576e1cc93c12bc2576a8c4d189119557868c48874abb701a437393c12bb609fa8c4d2a72311576e3ae8f8cabab3cb472b8e11117a1d9c99895db0dc61c1c37f8ef51ed601a49b185e72baa1a9aaedc7cd0f621ecc2f383e726c63bd235cce83019a0d3c3e692a5074a077c81e86b90d361b6c21f87b107ce179c08c95db1e5a37547b38ef500624d8c46592a706224cd42b58e02abb737a478182a5107d55d6aba8710abab0eec3ae827eaba7153cae793d8aba3505479654e5a78253921e1cef50f3211a42378f1307e60a841e18c7aab9f010c2a793baa9cb3a0ca728f72aaeb37a4ab6c2a51e0553963cc93c9073257a28c4cf931e76462473152a5809a4a92a70ce83012d51269e08f84a7933dcc9b9c7bd1f253a0e2a68e82a6930a849b94e8382220d3c36a870b019a18dc234863f1c2f3abc2d18e16905f1fd46f447aba7823d4a066c0cd0a360d3c38d470b8dee1c5a287c7cb0fe903661a786410c5e163c131858c819b1c2c06c850f0a360d3cae68dd51e822d3482482950a4a0bbc1be855f1eae061c2ee8e031cae4f24001cea503ee07040668003107a20ba385c0d90a1e0d3c2308e6b20921eac74185270bb6183c7a5959d0d4e1c2a741ce6b08c2176c3078de12b3a1a9c3de8de49cd73a0c6e6851f1b9122869a48dd10a4e3cf23d5c50f01b24d2428d834f0c6e11a43d585270a3e37246e88b4d20920a542dd8e6b02220d846dd923f12791eae28780d92692146c1a7863708d2373479e852d1e4a2d3482482950b7639ac0888361247e24f474e40d981b201ac287851b02325124a5787ab0daa2284a70851d1c52168c7ae54e19c42168c79954afa9be0a523d5d5e50f55512608c850f28921b5437095e51e81512628783d70232010c28d834f0c8218bc13583110b260a54af2871b1e810366021850f0a360d3c05280d909d61a84354826d0232146c230846f2bca53849db92cd9e821eae796851d1ead03661a7851b00861eac00e80a508c211bc12693d703c24b3406c856704cd4b36320847328921eae1a780430a3611bc31e824d2599143e28d834f08e61904237863d049a13b428787ab008601c4089810f01724b3601393bb27ae04ca287c50f07c6146c9668f2d052a52bca6fc34f0c8218bc09295b30b2552be96683e3012f1f2c04b8f72a59b143c29787cb1f1652bc3e087bd259a0e647af80971f2552be31b84ed049a18bc3e7864108ea1b843bb87cb1ec2025c7ca4f8b8f9a50547c58f36a82b1f043de8f0707323cd23d5c24d0a1e3724370863709da18bc3e7864108ea1ddc6f283e30f563752a00c7c11b891eae2ed87bd1bc1143e27687cf08e619043e684750c6e11a4317846f049a138ca0086bf0a5a537c9e287770d6e1b8c38094af00aa01ec03b80710a1e36dc1fd83511b5e37046f28ddd079a0cac1238ceb04fe1d4c3d59414a95f5004296824d29be4f1428d8529295e37043e784ed0c6e18bc32084750eee37946e8834f08d211bc4208db707f60f343878c7aa95f0934276834f08e61904237863d008652baa70d3d703c20ecaa6fd4010a5a146c8b754c38f863c3a8b7c6df0db61a6c35f84e3077245bc02a807b00fa01c46db8dc11bb237846d786e91d0a377438f832b2986535696c8de4a987091c3b583cd0d321ede3db827ea8030f8c28d94011baa01c48b7834f07c650046ea851b00e2010c27684730c8211bc31e824d295f09ac9dd93d70266009c06c944887c7093436a83e2a80314ac271851b069e3d5ca00839925b23db47b786c90ed6210473e8059295e517477a83cd0de63a140888e2d1dea091c7b5832b04fe)))) (q (q (ReplayFast.packedGroup 6 0x1aec03881a70ac650e449192dd11c2049c01d8def0a7e4f5a1ecc043034e1c7c066834f1e5a1b142b181c704d62b8c1778c531c05071e038869b07b1069e0d381c708d913d637186f70df21bf47a48f4f1dda1c7c3b5824710050ade3e582b6838f071c1f18097034d071e0d381c708db04843d541c7838e069c74293c11f19071e0d38777038e0464372846d019a0d3c27a8507254e14e43ce82ad19111e7623686bb019a18dc2348f0707ba37dc085863f1d29141e37286bb019a245c3888e65055a141c77244f588da1aec0668dc509ea245c38887c30f8236dc6f044f59b9211b435d80cd069e4a9c1ee8dab09ea2b8a3bbc1c7075a4b643db43ad87321c349e093c8838f046423686bb024203347928dcd038e1ddc95389171cca3bb435c83ac8eef03341a783dd1bfa0c44a50939f1e960e947088e4e838f1b9435d80cd1e160ab4a16891712364a9c9de83dd1bfa042c71280571d3a071c73b45078e1201f429c92ba89eb14e48b744759ef61ef496c80c688db4944a2442cb9e621b6c0ffd4151f4d069e0908f3d07c63d5c0d381211e7a0f8c7ab84ed0f9e190423a86370c5e093436f8777073230ca0d3cf5f0f7a4b647b04121834e0364236812109ea141c7ab82cb1ebe39843ce834f03fe40f41d294c28f3b0bbc09081a709ea141c7ab86bf019a3d6c3ce8f5d0e3e0c4464a479d89ea069c3ce83111c011e7627a81a71eb60bbc09085071eae1afc23680cd0f9e00dc2b583dd11824db44168ef1054a374408787b91c510b2e35f80cd069e1f3c36f8e6115c63d6c700856b07ba2304490879d05de50e47ae936d1de20a9415182ca8f3b1b7c1a7826b1c26010c78782ad1ba10b2e6e882cb1e1d141e0d380d90daa39bc36a84f50242069c066834f0f9e1f341268f5b0a0e3d74376871f1a5a1adc37c86fd1ec23bc43ce8ee31c011e7612386c509ca0f7445e933110061e749b14d2d89ea069c7ad85071eba1c7c09086c50daa03341a7801322c60bbc5718c959c0215ac629cf3f07b9141e3e7937489eb1f3c27a93750242141c2b18565034e03647308e0702161674718450789ea141c9b08a058b3a38b2283c1a701b2141c0668d890aaa043c0d38507019a03646c48555008613d41a787cb0eca4a24571826b0b3a0d546f687f70f9e13d49b681210b3a2384953891702421afc37380cd1c76043caba48e381b2398227ac59b034e048423680d909ea3dac36a8e611eee158c36280cd069e2b8c705803707ba2304463882d104e238c6ee805d0112167471a83491df60a8478d93f91cba070475748e3869e1b545718e0b0c8218dc317863d059e0bbc0878e330f7302a406544f58242166c0d380d91cc23ddc2b18507019a1c346c4859d0aaa043c71a4121834e03643e787cb02423cb436a88e3034e3ca427a81211e5a1b540d38f2901b21f3c3e6824d0dee1adc3dc8dfb0ad22aca3dcc34f02423b8c7964121834e3ca4236834f0b3616747998e2102423ba4152810f1b9111b6236834f0f7237ec1318e6d1e611ee6236834f0f72392c02681a71e5203640538f310ad23242471c7451e611ee60d3846d01b21f3c3e587b92a0e3cc23dcc1a708da3ca406c80cd069e1f2c3dc8c8b19061cd42b48c53062237ea3dcc46d11c63cb437380cd034e141c2aa8a050d361b7c64a8f370f7220fc77447b99e6a3cb409a87b90f864f5264ac46d11c65742502c8e308da3cb450294151e6d281623681a71e521f3c3e6824d140a1adc37f84f4940b069c2368f2901b20d3c502856915c637ea471c46d069e1f3c3e6824d0daa238c79b86f9141a1ada471c34f019a11b436a93df0f4a1e8c4718ee889eb166c799446d834e03641a784f51a5a325436a84f50d8a11b401d81a7019a0d3c7069425073222f44638f0f2662209c7228dd10086154c9dd93251cf2241c7b04e4580ba3912706c13503fd325623681350c5e18f464a86df0bc936ce09392951c19325627a81a701b20d3c64a8f571a5b158c6484c9589ea11b401d81a7019a0d3c57186c50dce1c4448b92a7024e0f7470044f5834e03643e787cb09ea541c7ad44f588da04d40d380d9019a0d3c317863d0bca13d464a860d0c16320c2d88c86992b03341a78d2d1b661e8c64286170b6232526d9c7a3191934b636f87cf0f9634b4189874c9a5b3d9c34880c689eb1b9c945446d834e0364066834f08da13d401b85651906281427b860d117a4a9c6468767122e1e8c6d98e531a5a1b9c2e94e538f9e1f343e5824d0daa1adc37c8745018d36ce0668e0d1d0634b67b78eff0d4e56e477a44f588da0d3c69693e3034e036428380cd1ca646246d98563190613d42aa92a7122e38340898e029c1b1b9ca164db3869e36cc95283a50db640f41888e069b670d3c9f18e0d1ca64c5c1318db2a62f3c5c3e18f669c1b0d3c7bd82631c19462635f86c91ed9394e0268e531d071b54066834f0f9e1f343e5824d0ac6320c502860d0c2e1adc64686f90f461fd47ca446d869e069c06c80cd08da3d5c36a8e831eb646242b58ae31c0146263e58c832293185c3fa8f6288db0d3c69693e3034e3d7c06c80cd1cc23d6c2368e011cdb044c736446d8ad6320c30b846d1ec61f0c26e8f0e9d071b54737c7cf0f961d12736c1a701b2141c066834f0f962b8c18886d50aaa322c641873518a50f7601b83dc9cc3) (q (ReplayFast.packedGroup 6 0x4472213c6a90d661ec21eeca9f084e185c28585b70b5a0f72303c6850cfe49922dbc50b0c1a185c23a894b15721aa427686b309d61ec43d1930d0b364752285c6532676212c91e85ad09d6142a213ca9f0b5a194c27584270c2e0f7433b8901109648f4285c5972a2202ec396859108d905de05e872f1002200c0bb850b0f4e17ca1eecaad0cba0f72299c4ab099513d62b4912088eb1234425923d22fe165a236c5b11565109e2b285631ec90fe627584f1109648f498c8807026a1dec2f243e38d123ae4344867d0d063aec93243df8e5a50321eec4ef09d653042c7872d01763d921ecc4eb224d0f0e118822d15d50eb62a8871a84fb0f7c13e43a78d361a943a4439980ae14bc04542cb80b20b2a1a7c76726620fe49e3434b80ba00bc1a542cf8d821c42165c02f037e0a9c04641ff8f2656720fdc4931b7d071e115823515dd069e36283dc82f71c3c6004121823e4cfa066caff17fd02860fd817a812f32643878d9281031964ad14003869e0204824846108de4d9405080812bae0d3c82483a7012e1c1c001934b01024f04aeb80970e0e3e541d680038102575c04b86fd0005025e1a7808120920e9c04b80cd000604840668003075a1eda090c0a12695033604085470bb252ba001c34f010241245a695b30dc24a94050837d05de3d5c72b8e030a861f1401982951baa157c001409781020284aeb86f9019a025c7ab40cd869e020409295d70dfe1c1409093c11e063e3412380810a860a541a79049074e575c3718b4d05de069c0408543069e03343e58c8b054a2e5a0d3c55f1ea63e4c7c284e50d7a1c7ca1c93cf123d048604080a10f964524a5740a1869e020409080a1034e04947a241a78b5a020429994ae8243028404095d7069e049409081a70b363dda0d3cf170dee1bfc78e8f6682430284040834f024a16b4a5795d700a207947bd85471ece166c7bb86ff10ed036633787f4814302042d694af0c2e02042d680a1295e1f2c2a4882e81930f0c7b740a18b5a0204aeb834f0f9602842a380c90e0656cca6f86170fea0364ab68f7281b332442b48e0e8193020405085330c2e1f2c3fa8f8d0b363d4a050c5ad295e02061a7824d034e02041f180a1257e1c2403e93c50dbe409c19f92b50c02071c0648f870b3e38da064c0c90b3e181a064c7bd1c710286064808107c602840d380cd049a03647968ef500621b142b1824700b64cd445e88c7104e022c1508f1307323db40ff8f6b038e1bbc09041ff89da1f3c3e6870125121ada0e3ce2d0b3e3daa090cf2d0d8a138c0908f6b0e3e200c3b592d91edd04861a3842681b303647c5808081b3069c0648081014203349e692a7122e399406c82ad1dfa3b9206cc0c9034e158c2d680d9069e3242064c08107c613b405081a7019a0d3c3e787cd049a03242368f311ece00c42b28e07009204847bb87010d6e1b7c7bd81c71df20a9402d831104ce022c40f92a71c221f0c72d83a51e2d071e236808102423ddc1a7807d204d0486236808107c63d9c12681c702423be20e3c46d034e032479885651c0e02041f18f67014200c406682a52136042c71840c9834e16b406c80c91cc23cc2064c08107c6069c2d680d903fe028401881a7264222f43b3846d0192020405081c71df21ba402d93c707761e9496a80c6838f02041268121a78a1b7c23a40c9810202840d385ad01b20ab47308f17073211d2040c1a70b5a036409080811cc23d12040c1211e4a03247a086bf034e16b405080810aaa138c06c80cd069e1f3c3e58563279a362c5498c83117a0ab41528f0b1dda0e649b68f4b1e921c7c37293ce819302840908f250062069c066834f0daa11b47a286c50ac64cd4460892101920bbca1c93411e9103260908f25034e11b47a28563014200c406686c5266a22f43b386d509c60d3c3e787cd049a42bc8b180130d6e1be437e84f51e9e3bb47a59349074e3c2a050c0a102420f8c6e682cf05de3c9436a81a70b5a0364066834f049a39845718f451bfa1b142b183dd118224843e787cd28723d2437b8ab30d6d02860d385ad01b2048406681c71e4a37347a0846d1e8a044c6fe88e1118220b46fe80370ac618dc2348e9d0b6e043c712863f01520284064823716dd071e0d385ad01b2071c1ec82cb1cc23762236c1a70b5a238a165c121049a0b2c02181a70b5a0364066834f0c6e11a4237853f03a211b43bb93bb2b7e51742b28e671aa63a3c1e68eb68eef010c066834f0c6e11a429f93bb2b7e3aa41318df287b3071c0d385ad01b207fe7308f66838f03340e381ff07b23dac31b84690a7e1584283c63f1d490f66066863708d20f64799853f0ac23e3a1ecc043069e11a423783d928ba11b6038853f03a202949dd81e107e90f660d38563008616b406c80cd069e0f6477d80710a7e320c05282a303c23c6a1ecc1a70ac6033431b846907b214fc2b095dc87b3069c2d680d9019a0d3c1ec82a30a7e320a1ecc071008603341a7863708d214fc2b080a50c7e078474a41ff838e13b43e787cd049a37546ee87010d6e1b7c6f087bd29a9071e0d3834f0e3e071c6ea8dc90d761b942b181ff1b56174c47088bd1182248439b859f1b5e0f646e0833f257d0f666e484e3048e0a8c4018dc50efa433a0ffc1a70216167c6d741c7838e0f64021834f04d60c44090824d03fe010c1a7826b05de) (ReplayFast.packedGroup 6 0x2f8c94d835b0e92374c3d3811702164d0c27687b70eba291a71ac01b0042041c9a184ed245648142d190849c0313ac7004955a50651920efc1df12a92e1e255842312392a5e2058b86952304149b34a7d8b6216cc54b49838bbe0eba4b7c4ed09e225bc4c1866d0346182250fc23b046e29f454889b12a5e4fa450f4a7189d613c40ad8a709c6714249024e119fce38447f74687820a1a1a718c5650ac6407257fc4ef09d62bfa714c3630e29389625493c29c430ff49a74e118a3e3fda6fbc6af0d4237dc3a44e0d8d5e1a843a386570d062b4e90987a78f4e2b4a6e2c4ef09d656b24cccdc5092120be0318f7087f320bc1fc899894df4474aae91388ed31e9453746df8dbe1da2703c4ed09d6477c8f9851f241538066e4932924ad286635786a10e9250d450c4dfd89da13ac7528e990a3e3a726fdce6b2b9937de331874695ff199457f4a538c9a294a6f9d5732476534a2dbc5b709da13ac88e8defa252147c89b4de79bce51a44ba4de7847655fa6f0c4ef09d616b42c6846c9bbb1abc010847706c20bb26ecc64d08fe5702525c64b0902570213fc4eb04fe449a4f9c9f3045a271a4d2c9a5015a292a6e4c4ed09d637247f8851f1ba3149c7f04dc989da13ac8e783df23d9241646c89048b4b14242d24dc58bbe4c2a6e0c4170f061e64acd4db78aee132a6d5c5b10cf1257611d823912b9293e4bc89b3149e294e11b8daa9433294c50c8dcb135136be3398f9d120136ae33a92a11ca136a621484de9b1704f40e54d538176466a696c6a10d6637e43cb4a858b1250145424c9589da19b40c994bb2aad314e100884b116214ca619c1611451113620b878309024a3ca038945089a3ac25ffc2dd172f03e47804aff81be163a55cc799269d2ab63fa914a9553037c2e44aa3a72224e254ed25929a52a4e2508796950b1d24a0d4a798942083a538c6610bc9296e06e85c88767123c1d94a418cca526a514c4eb09e21e4c32f85e493bf442c7da8527221d26d62908fbc933f1e8c9408db89313123c21a83632916118c1b093b892c71f2c0f6866724c9250e8ef856b20750ece1b8842907651da64da89cb0d5e1a8400984eb004203a43a6899f28ca1cd44a191e72086236c2b2867a8eaf12048784725a42229e2378c371085212e41f846df815a2adc35786a1002613ac01080e90e9a28d40628dcb2062410c425856307b113862d893e887f320bc4ef823512c509fe276913507f2147c8a241df83be499413f84e11d7118564ae89bb02ea2662270c4eb1e7213b47a881ed03de1aa435086df0c2e0f3c28f87131ee109fe0ef926509d613c42f284eb1e7213b47a8846703ba074c6f38eb90c361484adf41df88de1184001827f0aa6077c27584f10bc9077e0018ee109da3d4c23484eb03ba074c0ef95f31e423aec1c395bf0c2a13822a9c3b703be0ec213fc4eb1e76000c770803d0d9213b47a9846108de1aa4012801b0d6613c42f2827f06fa0ec40b383e70a36183439287b1117a231c7ca933110e2241c1308e87279206b41f285531e060a746f443e78f961aa435986f107ce182c3d88e7315351bc62768f5309d63cec00d80130a3e57cc8628f7287cf25e455189b3153a08dc056427f804a004c0b5827f09c218341f38a4e89c31aa435987b11ce6296213fc0031dc209142758f3b0d9213b47a986af0d521384012801b0d660e1c79089890a36183439287b1117a4b747ca876726621bc43b5890711d23a1c0d683e507763c0c034827f06421d5c3b48f8c93131f2c1f3878315450f9e2768f5309d63cec230851d2be60f9c7b1495589de13c47c88f930c89247e7e2829d220d238e2c783190e8d21de97c8672905f20bc4ba8229136120be117822b12b9205e21094568eef19643e584ef09e21dda3e2c22f1b511ede90691fb0b3a41f23d5c8510e8d1dde0f787768f4f2acc39a8a308f3b12f49fa47778cd61912371c4c329691b7eac089888d8b1f443fa4687898648fa285c6170a151a062cd91508bfb166c89945a98cae5302285ca9f09da16a42fe850b1d36147409b45fd89da3a7428f83f91d49142e303850b026d16a62758e99224e3a5c30340ad8bfa13ac276911b015a16a41fc911f0a4e3edc08c911c8bfb02b42d483f90bfa147c2908fbd023244da2fec0ad0b520fe42769129225614b408c8fb8884f17f421345a9815a16a42dbc4ed09d616dc88d8523223d16de28e8529225516a61fc80ac8a1713b427591270a3a44d21fcc51b07c71aa4350871287bf14b47f443dda50e372a1ecc9010cf505de124824b101104de1f18e9f1d42181c89f40ad953e185c05680250036004c01083dd0c5e18c432e8aa907b205dc4a580ad0ca61abc35486a10d66484453892d1148204dc4a188171b960d5c51443dd815a2a7c1fc894b0c1a2ae43d192b1289a29041ad8a84826f1abc35486a10d6651949478a291086296a056c3dd0ca619e409b80ad09d62404425923d2632165c4039511026a02ec3bd83de826f0f6409b890102ef212c91e85970ad6544209bc3dd0ca619e2056c3dd0ca619e44aa83d907ba2a7c27088ff12022374475884b247a4c642cb88072a2200ec0d386c9117a230430d860d124220b43be897d154e04dc0bb80cb015202b4a1c85a887b30f7428587d10fea0f62285c50b07b213ac34086871d323a5c932450b89d6))) (q (ReplayFast.packedGroup 6 0x181c03f41df84fe2b3435480130d421c4c00d87f703be19f43358e0707f22bfc2d78ab283bf142c32a86a10d66077c9328d2d0f2e177c237846100060f9c1d7427f80261a8400d86b30cde1a1430f827f1bce135c33686611bf213bc4b1879703bd09fe00d87fd04fd1a160098a9e8c2b177c3f344f188fe14ca03fc01b0eee26641fc40138c2e006c3fe8acd00264d0c27684f122a244d42a7807e8027185c566801309e311b411d898e88db006c546401389e2185c566846d00261a12278c61709dd11b600d87fd09e1004e00d86170026146c9a184ed09d616e42a687fd228a454489391351f8a4464156803108d916a6899914f0b3644f2286c62f0c6e1a2a285c01b03de07b41fc850a89e34d0c2769151226a01fe2cd913e8027006c009844108860dc49a186a90d4213b427587150aaa16e42de8acd09de13c40f78df911ee135c36f91511d76492c03f44f1802613b427586a90d421c542aa85bd09de1a145664013803613c400984ef0eee1fda009c4f10a3613b430a8acd0b5216e42a68013226a135c28680dd2a2a506c3d391fe8a1b1abc35084ed25261d1428691fe80270a6456687690d5e1a840098fc509ae045c94987451ffa14361af87a680272b34350801309d611b4018802b005a00bc8939031214e45cc26b80dd074a09ba236c05d0dda16b400d8acd0d521acc275808b103e20742d192a7266214342f387b10fba449c8f5907709ae1ea4086846d2526287a3eec6af0d4256ec44f921b228a1d24a9784d68ed34d0c27684eb243e400490191e900ba00c40458717903e1a06953889e8b5313b427585a88c2b13b4275861489e313b427584f10d021a1600d934309da379c8a891350b3644fc2d1811120b913c627684eb09e21a0656686158b7a16a6169855489e3006caca44ef80361ff226bc01b12ba26c411b897480370d8400d4145828a4cba233c4b908cd12ee21492ec88db1e643d1896e87c744148a7832b20b501fe3ae89a4805321dc908401b87c6271c00d8029159a01fc11b898e87b319cc97c930c80ff28c40148acd08da193403f85ad00360f8c1ec84bb1202212c32f84eb09e212248cd8201017604d42f28a2909ae16e46e28a4f0fb609fa26bc3d91b962864529897c897701fc2d680290cf22b321ecc64d0d5e1a843a380ad146a12ec42583d88977372c8cd8ab701763712236c3e3138d119e214934e884f12dc41243e380fe198408b929886f73f5c14e82ab234505ae48f90f8826f388c23b4063855a0aa47e74025a03e43d417c9146804344d42d1905c80370d8c00d8025002600841ad883300fe0464350826b026e1aa438a8a0d004a1acc7e384d9086210d41bd806280ff01fc0b584270d521a8427684eb06c6044c38a855483f31a0489a416b953e07e41f1816b1b9107e603f842700522b3494d810903f2027c1f185b72b021e7430f41f980fe109c084929b0d521a840098717277607e2213c4ef09d6163c6fb859083f316dc0148acd25ae27ca0b5c0290b662b32051c64b10221f5a03fc029159a01fc53e807f0d521a8405183630e31028e35786a10e92028c03f920709da47bc27591db0a3e1a84012801b002600841ad8363106609ac7688a0281470d8c051807f0e5a1e9c54f80130d4209ac041816b09aa00a4566801b002637242db80a52776043ca4b821f13e5028e1f1807f8d4213b400984eb03f2119c2aa807f01060b1c135407f8d5e1a843a481f908da05ac27684eb08ce15540fc807f014628c417c8113206d028e03f8a3105f213ac27684670aaa07e426e8113205e0aa40518a0c80ff1abc350874903f2119c903807f08da04dc25d920f0fba499426e91b70f82109c063446d83f200a43fa846c89771f0c26e91b682d7004c27580212836484c074894302d640ea236c6af0d421d2456944678d521a8471441f9805211b4566413780522b340fc862f0f961abc3508747298204da217ce171d3907e608887cb00521fd49a184ed1c763d4c2d18f8c82d70be451241378d5e1f2c350874d0c5e37843d38f5a80534d0c35786a109da00a43f986850cfe1a241b087470b521e9c03f92651e8a3ddc2cd8f5a80530d8401486590d424d0c27686570d5e1d343d38e0d23fe166c911406389a6135c1ad8ddc8053018c33480290ed205ac3bb86a90d661ec41ad8e34805304dc014816b010212543bb86a90036004ca4784b909be10bc30b83cf276e029470041f78a4614bc7ef413780c619a431c802902d6020424a87770f961aa435080250036004c09b81f7291e10a421781a904da249430b93b7014a16dc501897913c22a6c8758175217507de35486b30f621da48ab413780c619a40b584950eee1aa435984df097612e43dd876900360084083934309da44cc8a785a320b5018e345802982d6374c39684950eee1f2c2d6867d24ca119c26f81370b7a17641e7811909da13ac014806303f105ae354816b0cfa077c30b924d0c3213b400d801309d60d8c54f80a51bf620bc932416b8c3205ac52386af0d42009400d801300421a2c334866b0a1606a4471874506c203a43d390432162438c0fb861491c71abc35084ef09d6238c2d44e3781c2163a0b5c6190d5e1a841b08747148e177c354802500261acc0b5860b06c61ec4135956308521da406387a70b7616a23d5c7ab0e89291e83f86af0d42) (q (ReplayFast.packedGroup 6 0x1adc73182d71e060fec4958de9079a06dc307896a851b0a1496c8f950bb64dca142c285051a0b2c4208e86859718dc234816d1e3d0a367b182851e764b647ca87cf0f960a3470782cb0c02320c2b18f8506321d344e783ee8c033d8c142828d1c1e0b2c96c8f950f9e190431787cb0b1a0c644e78f730f7a4f947c942cb850a000c7708f3b0d9a00f496c8f9502620ae41698f031ee61bcc165855f230d0b2e96c8f9502620ae478186f305a63dcc1428f3b0f9e1f2c16585631f0a0c643a683ef8dae4f22165c0031dc21b3401e9186851b3d8c79d80031dc21f3c320862f0f9602ec2b2882f0b1e37c417787770e990a1679d82851ee614b42948de9050f04647b142859e7604c41428de90a5617647b142858df604c4317863d00e20b5c9eb93b70bc906969e88f02826304c479081a525823e543df89431f25069679080030f9a11843e5846f1ee61f0caf48f930f661a6c48f4131850a04c47a98933034a3dcc30095e8834b0a140988f530e120694234846f0d1e55bc1fa413180260a1412787cf0f9a04c47b986fd0d6e0af44a441319e42000c77081311bd20a9c01785270d820a1c74382cb103e4b6c3838260850f0a141f795e8850b0eec79080031dc204c46f482a7005e11a42378f0307e60fc434a8f53119a21d496d90251f261c1c30282610d221b047b941a59e42000c77081311bd20a9c017846908de0a1c1dd87bb050a3c0c1f881a500f63d4c466887525b640947c986910e0e51bc7b94285850e3c840018ee1026237a415387cf0f9a18dc2348075050a01f403c828d0512089c7a98df512923dcc293863f18be006c5fd49499e42000c77081311bd20a9c230846f0da21b4caa98f932be60e1c63547bb88d211bc1f9807907e90a1e79080031dc204c46f482a70f9e1f3431b863d0f7601f403c8f531d0e25247ca8609078a17ac63b8d55050e57cc2938df50da63dca4a4c7cd1fa91eee4a48f950f764b547a947bb92923e547818f2100063b840988de9054e1f3c37a87bb10f222a48be83211d0e01cc71d832b2bb23e323ddcf030dea25247ca8f2100063b840988de9054e00bc3e692dd12ba3e4c81288670ece22a48be8e8700e6181471d87bb06561bfc7c6495d8bb64b0479d889f1ee5252678180551e42000c77081311bd20a9c01787cf012221d496d90251f2625bc039807b1c763d4c4a485a312ba3e349ba82d892df3c840018ee1026237a4153802f1e0601540488879277a3a1c4b1c1bf010d25262ed95f29287000c3e684610f9611bc4c18d4c923f260c9c7470780063b841c383851f26177c73141318232000c48f894325ce3dccaf480131ec61f3c3e689491e06093c08992cb0e0e1adc70781311f1a1b6437285d31e7525260e88f530b363e3437f883e9287247c79080031dc20b544a48f0305363c0c79089431ea625746498f9492bb11a4237879907e64cb24a4c11312e204c24a1cf2108d211bc9d681d11d0e0fd47ca83c518e5247e7b18f2100063b8432084690c5e11bc48f8f030536250c16a89491e7614747a993ad03a2273c74383f51f2a3e142c683c50ac631d24a4cf63123e250c16a8f2100063b84781829b0da63c840018ee108c211a423785dd0bb6233c99283af21663a1c1fa8f95078a319a4a1cf730a463d4c0e895e8923f3d8c234846f25960aec48f8f730a4614a47a98f3b119e4fca48fcf8d1ec60d242cf8e3a91c70a640018ee111c63c84153829b1bd23c0c03793d691c70a640018ee111c637a4155871b1ee5238e0ed8071023201ac7a988339ec6167471d482f9e763e140018ee108e61904230862f1c1e0c7c2ca82f91f9904c67c28f6300063b84239864108c218bc2c98e0f063e15a417c8cc6825b04b40988459099d1f7679382028f4f10546f947778e961b642c747698026034c61247258026035c8bd46ed8dda42d47da81b721151bb68438fa3036a3ea236fc6df161a105c58446df883a108c63446b395de2c341158ad68d5f00c4a85808a8d43003c9d745b78b663622236d15f1882375c5f5401ba5a248dc98740138036183c00940ad885a45da00dc6a1159a02b400d846d002616dc4f3871d2b8a276461989f88b6f11b425586a1159a006c357944d267225344a8929d11b616dc410867b0c4216742f645b78d422b3423684ab003616dc41046af8f462b022dbc6a1159a004c3268649137632f455340ad802602b430c8acc815b11b400d85b7015a11fc32680130cee23fc485923510321abc39284ef289a533c260819107fa1e649a78a628d5f11b42db864d003619dc480884b245e04d423f80131452186c30786af153629642d995928d5f11b42db864d00361aa633b868591fe48d4a2745b78b6e07bc00d846d002657144e587cb0cbe499433689bb0e3a30cc4d444ed88fe500a050c67712162064a7e401b8b6e1a84342846d0026006c35484ed0d662b340508239192a26cc4dd87fd0f621e8c71946a18c32004a342c46d0c2e2b3411c89c68c0f0414a5c45b79bf2004c35086b304162a4c53845779292242a285c42309df193433b84eb8aee13c226bc4ab0c450fe6836890087cf11ec20a84ca84ff12d43ae92fa83bf1204489407f8cda1a1a009c013153e09fc56686a900261a8438984ed09d601fc6fe85b729c61a0c33e926480ff09fc566801b03be1f2c3bb83f903da) (ReplayFast.packedGroup 6 0x176c2ee8131119e0dcc972807100d6405c8969131211a414c36180330152032c4188923287244bc38d80c88263004c2ed82950ab2156c2bc857d0c8618ec82480510dc2000c126871b0262377c83295e706ea0dcc35b92e50e0201dc0eb8fc11f79075e0eb82a52282415c2cf913683af440c87f859f209d04c60018fb922560ab4152910b21fa1cfc15a40c98532032412382950ab615ec2be86430abe2d341779049119e17741b992e500aa01c40358131202e44ac896908d216e414c05486bb0066047c0e8c0cb105220c440089230d2e1ce2098c2470abe0bbc27281312176415c84881d1203504c627282470abe0bbc151813120aa406484790b903a302a4019811f231504c6001859d20a22c3c1a2876481930a542ad9049119e0dcc972807100de01ac87e90ff0b3a413a036c2b320c90106098828d008203240e893c100da579c036846908de0fc496a81d70bb6089c7b085291e6d089e113852917b5089e2ed8b8c83af01b4234846f07e24b54af5406d88de228438682870bb6011423487cb00da0fc4af587cb044e1fd2036c1d700d9089e30586a683a30324020870d051a04c40018297050a0b6428782270d123a847478e950f823adc0e88e9d0b3620fc37f8eae852f0324020870d051a000c31b84690c7e0a1408782d8850b0a34020828501930b5c9e880c92596043c1c340c9851a0cfc16b82c30262010414b80c907164604af5438b800611bc23083af0c6e11a40f195bf1cce2cfc6dd81b71c810a5e001846f08c20ebc9e8870d0f9a18dc23487cb27821e5c2ed869b0dae0a5c14c93a11e8656fa14bc0030c6e11a41c583cf25fe0a5c1f78ec30f823b721f7c3ef1e163c946e689271c9d0fbe71f94011bc90e2e0018e9d1d1636ec74c8ea11d5200bc6d9438980de0aec9eb433f851a010416182d70bbe18dc2348eb3079e4bfc14b95ea85af0b0c098828d00824f4438682d72782228216bc46908de01bc15d82d7119e046414342c3826201049e8824f0e1a11cc320846f0c7a0d0419f93c1071201bc15d811327ae0e1c05c82c3050d0e2645083868587004c467804505850e1e31b84690c7e10ba16bc5c707ea0a3a15bc02f00b20232142cc89044f000c14282271d850a1600182a905463afa113c2a9053e3b92020c0410262397c38d41dd88123b52064c00301923b0c76d83891c8503269a383870716391a034c6cf0e8d0106001828d026201046ea806905b2077411380c90f9a11a423786950e0a0fc43d941dd851a3c4c098804100d2000c7698dd5054e0b6464440698c6e11a403493d91baa01a411381dd1e5a14ac9e08f5683bb093c9e28f131cfa06fc02c80031da600bc15386dd1eda21a4812406980d2180c499406980f2093c0018ed31baa00bc78982a71e82017411380690366023440f92a725b640947b681dd1e5a1b34a0c41dd80061f3423087cb08de178c36e83af0f2d01a678982271baa07740344227a7820a120eec5dd00063b4c789846108de0ebca848e5680d3004c6ea8f4100ba000c76982a70c6e11a47968dfb17fa395c09480691c06011c0138ea5015e18fa034c0031da60a9c034809102223d5a048ce2726a23b3a034c63708d2141a020c28d026218dc23481dd044e010408782cf02324f4402282870a0d01060018ed31e261f2c77a829b00da003c02080451cae3cb446288670ece0adc92f86051ede024403485131e810ade78980031da63bd414d846908de0eec1f988cd0d2a3d02036c06d1c3a0292113c1dd00063b4c1468f1308c211a42378e7d044e0df41d883af0bc6010479682cf0d9a00f41f88ef50536019413088670ece024447e8f6f25aa3d02113ce7d03ba000c769828d1e26190431b84690c5e11bc15b8387070a3db472b85e300823cb416783f11dea0f0408c810f02263d5c71682271d4a380c2c782130aca309a167c2bb24590ade0ee828d059e4b2c08c93d1056d0b3e73e8f1308d211bc1f88ef507822cec0de8ea483bb075c14681191eae000c7698f1308c211bc0ee83af1cae0e141678f41021e2812167ce7d1e2611a423781d11ede0fd41e28d1e8597016ca9e42c18bba0eda15bcf571ed6166c7a0428d856e04c2143d5e525990a164508f571baa14947a041a58eba3432098c1a51ee61c6c0d28f7305a604c20d2c1a51ea60b046f482850a460a1a142c2c11bd204c414686b91e060a140d28f53107e1bfc7c685a3021e38ea160c131051a0a140d28f530dce18dc2348527058253dc2f386a707d23c7a160c0031dc2234448d82ce851b0a140d28f53026218dc31e8f95051a37a429382c11d0e18242f58909190a0ae478142c1834a3d4c1468de90a4e3e5414282c11e060b2c1dd8914859706947a9852700063b8401786e70d820b2c48a87a905ae53dc999932685af0bbc38693c90a4e000c770802f0dce1b0427282450f961ea43cf94f711964b6c48782610e5e0df495b8f8485971f2c3d28d5a858306947a9813107ca0ae429387a518e50a360d28f53021e04644194285834a3d4c09880031dc218dc2348299053e0aac7818de9021e01bc0f08119014a3d8c75d923f2762148cadf41a580063b84142828d1ee60a7c0d2428d850a238c14c862f0c7a1bec9db92730bc90a1600992d91f2a04c43e787cd08d211bc142828d1ee61bec9d686d30bba49cc74382c11bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x440c87a829f228124563a2855306be13542d681190d1220fc48a89fd139a266c6ec8a088aa70d5c1af84d50e8a270c5448a0b08fe13042518a4514e64b44203890c88770d5c1af84d508b2094400c824d003e043c085831f020e13045058a890e8a10ec0d487fa88771f6c35586a3049e094c12687151f8e11042a9843a8e8b1ac4351940510a21d1248ac6ab049e093484f88328e4311fc390822b0c26273440b89e4906f137488347878f0e1e0434c41a98c1606a2390c2350456257a140c42b05010fce9688a4483ab19ac11141a98e4220dc25586b50d561ec4127825303aa0ff420b83f707e605b40d48459098224544ea8a5504564e5c91b9442922b094c126891a83ab12ac0ea8ac30dfe4e5c4c88953276a20644fa8719845613c20eac4ab0d6a1aac3d8847f0d46093c0088253049a194c4a48959122a1ae43bd8783026a29541da83b70856116450383fb0c2e075438c883292b308d4115897f276a27924a4c47f28ad20de41b840b14e520de2558837272e4844535483789561c8423f890c8e432724240872112b2108c41b9457136d20de3058836928708bc791483793921c8426288372b8a26f2493c497063d1c864e487211356102c30789b70f9b1204a2b472193921c844db81970f9a265449389a71142184c4de4927849e094c126842d260e116448dc161075d228632582330902105c54e928e8f9b1c84a5d89b68e43272412782530f9a265439093b50322130421689bd07f6269c3258dc08f9b27243e6842d134e228448d86191379246e119864b1022246a3e6c4a90bce27243e6816d0c3226f4119864b060920de41b895904722612491c84b1ca1247e2c487489237192c84e4915a70a132a487d23d29252426325867691fb11ec23e8a1691c7199c53c48d18eba03e4a3a48bf917e28ba465c22d1411231635586a30e2922fe5688735155d22863c189c890d312f424a9278907f276c4f489bc906f20dc11d8237135920de4de8235150506a612780190046094c0d493b3035920ce8758fb122020a74879483182da4dea417c481099222c491e89c317c632f45179465155d19060ba86409053121411a94fa900b540c1a847cf83da1f2c25092788f9b1aac12786b52af11f0645893a28f7b12fc1a8428185024bb21a6c66f27ba2dba09bc4bd0cd64bfcade8ddb03de1f2c24a8dd30fe6137c1a681368f7705fc20287a9095e494a386d50f042d1b0600a800b0e1913e63358460889b129c93642eb85d64d5a186c4f9061a52b45aa430d861a35a43dd84a11ad6192c27c85c91a3e1b046a7823b11f204d422647bb89f234723d3c175060913e627c8c290d82353c1868d690f4e033c11d8b5514e6035c1a2810b043e116410547b38986041410f47a7861a35a43608d4f01ba32ec23e80df1abe19242d895608f2f1cd436e44f9861a35a43608d4f04661e5c33386651ad6357c06e8cbb0e6a13e23cbcdff01be357c3608d4f19760c346b4823309521e5c3cfc90b10324f0a3cbc30d1ad219243608d4f046636aa3c5c69712751dde91d930e8e9b108ca69430d8c321b041868a410b12128424c8b551a9e347c20a8d6b0fee10f43c185df23950c363608d4f0c322d545f18cbb1abe0c346b5874b0e6a37e468f843d0fee10548e2430da616128432d8615133219fc949930b0f9607b4059830c8e7f11f4a2b470d8cd60d1408082208d83525c5aa86c118521c346b482312536357c324835b19da1ce625980f908911c363608c290e1a12dc3f98d6b25362f8c6af8cbb28ca24e491a93970c163592386c6c118521c34a4b8b55046235a42d5835b0cb61a2c67687650cd2359400b875d02ea439a386c6c118520d6c00d8cec8e074e4447f46fd8926196c7e986fd099d1b065398493097a1c1c3358d690d8223fc91a92d106b633b2360c6c10e051c1e91f92ff05ad1c0e339929b0b62357a37fc4ab046a108c9cb923109e11bf6ade86011bb51b76240943109991b063248d5f0c9a4a6c5e844f98c8e196c33386651ad235ac6af85b1090213e235cc47f18a51ade3ae92fc8d2f4e444574691a472203a347c4ab046a11ec32994fa8c8308bc25493bf042d18fe21184810c7b08bc6f9463b89562082304c783082e566a048c52b012107f6017829d00b607f49e34605806214ac02d94da8c0302bc02380128bd748fc2e3c459041915f65a68f7d0b2115ee1da8b4d2819144e32c866b0942133c7e994c722ba088c0578012856f06dc15b450f80ee4b12283c057258513ee98c88370b2d11be11787a688c3195c2dd868a88bb062c0ca8768885f1c0c1a0827d052102ce39180b30ab9004e00988be83f7004c0fd4215802608521fac0132ab10fc6009954c87df004c782438b80263c321c3c0131e5d0dce00992e2868b004c402433f8026117216bc0131b7d068600981a082bf004c0af42c3802652fa14bc01325710a3600984fa850f004c9bb428580261e2a113c0130d6d009e009802683af14ac9b841d180b2258a098c4e52b61032614a855b0af615f42af8b4d05de41242ed85dd0192233c1b992e500aa01bc038806b21fa405c8969131211a42dc82982470d8600cc08f80a903a1032606482950af21c6c09891291f7244ac2978c8882630a542ad85790afa4124af3837325ca01dc08d40c9852a156c2bc857b0afa157c5a682ef2092) (ReplayFast.packedGroup 6 0x416caf380a9217e393429b80ca862b146c0f080a5023201c489e85232265079602882c501f6450c0f282a51f861524136c10f03c2029408c905b00e215a20f2c0510dc20b141358eb504da0cfc26981e522a603ec8a19095062a3f0c2a48c88862b1af42988315000114c60d981b708820f8485f43ad8dd21b94882914f00fa0ae48134385a7a2441212ec1192279060629883b881f7151c07d89471f8503ee84a80fb04ba44f42a3905b0e3600b402b829905a60af488b91051236021c0c090bf275a1674899425d8a8e416c9ac85d92042445c01983ad1f86246c346829905920af487b838504b91a36369870a84bb441482d805726b24084043881f103a4b6c3b3825d04c2097c177868d018e09eca7c83e28e171c2c91988fc923b168c8a74569a26614d62ce913c81f714d403a910501f615a229ac5350ad343dc2a382c90e3514d684a85350692441229ac10f1f860a7448e91330a6a24ac2b0932b0bce453c89e86ef021640842b480c7139e0b4c88b935b1253180c85f491d923a247e088913c923b043c7e1829d0a4a042c165859b2042207c8a792db068e507c12f80c681f7043c7e1829d005e01cc85f85dd0bb642548a981b7023e03ea48dc1c50bba42523e1c59b2682453a15dc5db05071f0c8a9400785320aec84a800722a6384c87083ab0736445ca09803b855a3f0a003c03b0dca1afc271877d0f061f0c4749117048e001c8828147288e42fc0db82831f850aee9f1903d22a60e943e19116824f4b2c8a7911705760aa487b804307ae031c2a4854f224a44f42b187c322a64f8c8bc83ab07364254a09803b05de049c95186ba91fb453c2d191328ae31cd42b848898c961e0c498928e90db1284aad485588621a9a2e3c221043e18a42e346b38a0a16042bc85cf0c8906b6007800b03590f1608f83c5037206122b4c5690d8e097c76b95c8838f1acc42a8b7b038e2fe242ac229045e2e523c7c41701551e263cf867a8ef308dc4e9446f88f611ba2dbc5b10b6d01b6001806c8d771aeca1c43df8a520f7a201c40329d51db632a94588a271f3c28944bb897212ea0ffc49b03fd0eb616a83ac8c0b198c3c7425388ca094a2bfc30d17a102ce2bf80b28b17000c76c45858906543228ac2f9299511ce202922688774bfc3bc43f5895a3b121e3c49907e90e0e119885486df08cca984343846a3b7a19fc003161d0c8e11989ec85eb12d492242b580060ad2178c0031d81094e239833e8487192c64e40ab9b6e19da030caa324e100d63ae9150804b540c8a884d50fee1ac4355936b004a0a64462891a804b454421d80611f7e044c80f8119227602ac08790590152093487a803512c60c8c1298eab0fa2128c12180250fb6453417882f5104625bc3b6838310da24a43c442f1806a0f1a012c24d004a28ba055c6b10d460d0a030d151049a43d4191843b12c6116435886a30022007c14e80ab06de247c05d929312c6093487a9151087602ac14e824304a63aac25180608157093487a802f12c60a748a8832308761ac435190590222042c89d901f05e202ac1a1c55f0ad21d248a342f1a0b2042c949834304a622248a8843b1d5605f42518333146e0186030891d104502ae17880ab078f4c7c993406192c6454412988890876128c22c845300c2416419983431489018612690f5053a454419186b10d46004400f806106df407c08b913b06de1d2407491470cce4c2c3f385e32246158c302436f822e44ec017829d0646157c2c58605228e448c47e91410a5e0e6428a8e6480c3454412690f500c20c8e36386cb12d6451a121c2f1064627ec1ac8a1080c302a412690f5005e0a7403091510fa21aac121896f10ce21b443783c712524ef48a0858512ae146c400924d06d60dbc3c4914c92df097c1309147070625ae3ed914c878f1ba4030886710de1d9c9de93c70b0a0f241e3851b0a4e453c85e8695225d247e0be8a888b17157c089858b1f7e448c14e860491fb4bcc17bc59d225d094e8a8843b02fa128c22c88af12d6093487a817d0d621a8c1298a1b09120bdc4d6891f228d094e35886a304a6093448e844508fa23f4949930b0b120ff41d881170bc61d24510913b2246158c8a3496b899a2a224b1c6b10d56093c9b59102923b11f423f899c91972b2411c89c28ec31b3430245538ca224720bec8cb09aa1aac46586a312d60a6438a87f30aa612543e586b1049e0944129824d0f9e11dc26c835b09ba043c3b0817d1d463da47158ef306562682465c553092a1f2c35886a304a2094c4af896308ee18c431c8eb929ce0d841b1948d0e9227344cd84611195258e1ad86b10d561d8425c8a4514e6258c139896b86c6282a4b1c24f0eba46b24afc6b10d462a124aec40b28ad25661ff83692a3125267468e1506563ab248ac3a9087921a62108dc6907f12fc1fd47bd849e09443de4721899a22bc91a83f28aa707bc3e5886888771aac26a84590d46093c128824d06be10ec2a9831f01ba044c39091d9107e282c38a88328e431c8426092f50d561a8c127824d0e2a24547e38a0a922b076422047218d561a8c127824d15121c544e187211066282a2a9c55308760d5c1af86b10d564dac26a84a30e8a24544a4883f13862a2423f84cd115e48e4522930f13dd252650586ab0d46093c12689c30e2a2a243908eeb1dce167c48dc24f049a)) (q (ReplayFast.packedGroup 6 0x270c06f90068573093c126810f118a20ca12ec6ab0d461c543ff825c80df1d1403742b7a2d23f6c14e919c853f093c12881051ce90a4612b918c850738c480a42798942257a037c251049a0374037426d94de38c427a426b8532093c12688c509b10976127824d04b9060635582990d46093412787150301097687c8247a28a0a7c883423f8536468a0ebd1c1233e0a7c8b641d18916519439a936883030dec7eb9161054a4642093c62f0c6249e2090c7a5000103263d18000811b4904a22407d8b163c6c14d8efa80eb105c935406f893a0c7a036c47d08161e2a02cc6630fcd010e3d18f15272d00ee1f683eb08ed001e2b2851d1c324f844834001811a450c0009125000e14b47e1852904b9001e0009125011a450c01d8fc3006201b489e8075222e001c40f92a710c64f34470855f018e40848ab83190e961f6c1414007811a000401d804300da155489e91251f8600c400391430732416c03b806f00b64414384805880eb00ec7e1808d008600040368555048e44948a1871700df000401d91251f8600c4003808a80db0004892803b1f8600c4003806d22660174045808d2286000401d91250e2e3f0a036c5390085016602c8929256900ee0038001224a02348a18119227a00ec2e981d6807702348a186e90dca06048824007800e031c036803b1f8501b603a9105053202348a18eb51d6e0ab4155911700da43da01dc007018e010c01d806e80eb023403a9142807702348a1803b220a01d6152829f1f860f5c87b403b853202348a18eb51d6e00ec03692cb21ee0aac7e14007808602348a18007220a0a947e1853f0a9e0742003c043011a450c00390f705563f0c965806f8a7e153c2d44007808600ec14c8001224a02348a186bf1d6a01bc813914f0e3e0ad40249021034e15ac46088c325ba248441e94390e6e0bbc003826d226500ee0469143222e049c01d406f853202348a18eb51d6e0054005807500de01f482d8fc322660ab488b8de301920c1c09040c99bc6099c13583950d361a74964829105da09f2036c6db0626029c134800d00160e7c1ca892525921a94176827d051d010e0469143000244940218fc30d02010c7e1808d22863ad475b887501920a6415682a50556445c88290f727a244cc136914f00da08fc00a800b2846378c393827c84db168c2cd891f20b5091e02d8059220a25dc85f423f811a450c1908341063a4412064c917103e0004892808d22861afc38886e70dca44cc8a78001224a010c7e180310ac214ec82d404380860324899404380860e120f0c3772921010e046914303c243dc021823f05320a8c1369116847f078487b823f07ae031a11fc001224a02348a186e90d7e1c4448b92a7034e075a0f0c08d22861ba40009125053e078448b942c83c3000415b912483af044c81040fb8d5a1d22064c0fb04b902360468fc3019215442a081d1a27a44cc07dc59d021e416a064c71b01920236046911703a243dc16985d9227a07848a780fb263a17f207dc0fb220a1bbc14e8001224a1b34018824709c61b3c36880c722a6075c2b1871f117a23044638803124221c439b878104c10786046911701f644140e890f70bb244f4169829d0002449437b823f2682031c38d869d03ae14f445e8e052265074604691170daa0b3498e9133011a445c16686d50bb21f0c89e408d81f6441402d8001224a00c415081d103c221d443c92a7277a02340e290950bbe50448a941d183a243dc00091250a36148489986fb12c9078607d91050542016c000912500624cf40f0913304f24eb485f427983a243dc07d91050542016c0009125078245f413c86ef0642453ca0f80c7034e56d481041e181f6441415088a906420784063941f22b5078600095bb22490746000912503a2078440f82b7a54e4fda0f0c0fb220a016c000912503a20a84018808a83a303ec88282a100024494018851b0a4244cc37d93ad217e49348a9902510de4ef40e840fb857a03ea0c0d2cb229d03ee38d80fb0a7a44ca07dc0fb29ae416c2a6853481f70d2482d85a30682453a064c2d51f8501b614c902680031774000911701f60aec8a1400181f6450c00086e7075a44ca000ceb51d6e032488282b9000243dc02886e11bc601b415a826b226601d4183905b024310bc48e40018192441415c80391f8603ec8a182ab000100e6022854903c248b2000c2c50192441415c80fb2286425401f88672882000401c8fc3008a0c5201cc51b0572149c899897728ba24cca1b90be8003425401f886f277a0914064910500723f0c15b800122ae42fc0d984dd2855032612380c921ee03ec8a1829f030200e47e190950bb6454c01f886f277a0b2a01cd095007201142a485db05a2043c0f088cf014a044c500915320b642fc02a9021007e02a40904181819243dc07d914303023f0c02282d10629060628d80fb22860a7c138805b0a4e14bc899913d0302002c1d084d310ce1d9c13d811107c5134e84a803f058b176c8a941819076031c0c082f9022e40820f2c5f70a2d060641d80c701f6450c14f9095007209c475a8eb711f6219c4358767124209ec19081e5229e0f8c35d81810abe1a6c28241e58e021d8c288869d0bf61aca064c0fb2286425475a8eb700a21b841628ae304d64084177803303ca146c14a85d70abe0c547e182a50a4e44cc06485f70a1e) (q (ReplayFast.packedGroup 6 0x17bc47688d709c6139c32485750e5a1852300c4e309ce18044fb89dd0cc2192c94d952f2532278c4e880bb0c631cd42ba46018c022a3c6fc864b2a5e29343398a1d090e16b4a3287d714f61cb42c480df0a82116477b923e8c0318c430086728c63192432585608c0319c41bd45fd9c3629a22fac5a9138a139427485ef253a240c33b86490c9617d42fe8ab525362a3a2fec4e509d217bc47988470bf914463d185108bfb37e498581350396107452f45f58b52139427485ef253a240c3ba86768bb3139427485ef11e6217c11894428ba7093c47c45a9875a2b2a2a6c635050515060808540858b124c25e82c489b70eb42d889ea87e716c45208a7a865309cc194437b86f6114426d43c787422a3a1c3c4e909ca0e1a1d6c60b157e15341e383f3292e37e41d684e909ca1e8c26d85ed096e23ac4b089d7125a1074a4143ad875a15ae3f98998875b0eb44fb43c787e60f1c30589b9075a265a1f9c3c70a9a182cade82c302da26e41f9929d129a470c95889a28a2310743e343c78a222a2c1e3856b0bb2174c2d445d983ce194c1bd45d38ad60f1c3d184e909ca1fcc2e9948f0bda23cc44e89f114ea23dc3dd8a5e8ba71e8c27484e50bda23cc42f89f1131a162e25b858a8b530f1c0f384e513ee0e141bd458b845220922b5c3c703ce182cade816d0ad60fcc329929d129a186409b91c3256229222b5c4e909ce23bc1f9456989a628f22b0d29b15691546a3f854f8b3e50722a6c5111515151ea4b897a8a8303f41278a408a771e4c0c1453782fe39c498285ee8a6b3d544a5453188b23f4a269c4e909ce134a1c3c38727b5144630584f5157d00961dd802489ff1cb43bd886c89eb12ac26d40258d4e009226dc4e909ca1e8c9e5939689b3102c49d44d38fb24b4222ed4650e6a250446c8574885f19ac32d868a87e713a427287a30be90fc621184f087c713a427287ad0be90f364a89444878f182c55f43c1938a32f4558439f890242743df94d2870b0e7c1c2437b89d2139427388e506f50eb627484e50f460e7c2f643a194f6528c4d7439fa53a2534a224399954a528c4dc437b91da0dea1cac48f26bd07f61e681fc87170e2c8f1852123f10e2e296852723ad0e1e27384e911c90e16310837b8f4617b21b9c40b0822101459e4345a212443c28f910a866719643f34283857a417c05c426d84da0a0a18fc14b05790c563358279044506063259192807b00f40c042f9832252e40f180fd0202057a096c1ed025a191216bc11305d202e216ac49d041900460088600859b004436042cb80221172162c0110e0d0b0e00886fc857b004439242bb80221da2009c011002507ee00881fa842b004410a42b980220f1a14fc01107e10a5e00884fe851b00441c5428580220e1a13cc01106e509ae008834484bb004416b41a1802206820afc01102bd094600882c2849f004414b424d80220a32113c011050907760088226804f004401341a9846256920c0d3f70d9a431a0bec207041211643148222824f1d745ff40a188f6558203ec64b0b6636ba037c4b5248d00963d48000803f095c1c9401981d652ca008c01106c6282c00c801f04d601ba00fc01900220d8c0c08a0a803300441b086a30d6200643a38a2f06b629143558763049a04640878113003e0094050807d0b3e488c17c91988143044c08c801106c21a8c3588363141600643a384db09aa01bc0938643000a164c45f407da1020be4838406f80220d8c505835b148a1ac43558763049e137426d84d524f21d7403e40258226043c0088025201637b46f584db09aa49e2012c6b10d5600441ad8763148a0d8451786a300321d1c08c810f0226007c07c859f13de411c7058e09097a136c93c401f849e0934041801f05f2401481c832b2055007e90691a1065641e200cc17d00231ac435586a30d6a2a24037801100323c240508be30f9e28bc23e801f004902860088a89049e09444e1847f004a0d6450582b9003e2012012c0111512291425387208033004454480190142291425380248143004454486b10d56093c128835914160ae400f875f06a100964e180238c9a028200fc4bf20ce29ca00cc01100de2a240fa87cf003227bc00f8a4506ae12fc517857f08fa0774268898a803f004403787cf003227bc251866715124c3c91c88af278637fc5174019898600943ae8a44802301bc54480111592232c11987cf04f247644f74011951200444e1847f046a08ac4c589ef23864ed425583f314e6254c20588b8802301bc32c87cb1512004400c8023003e07b45f192930942528c517810b1caa11f4105898b045e108c4f7945725ea17e455e406f8576282c54481a900de232c12e406f83521fec56495030576282c5688a8900de0d9414f89ef0466292c15c91510b3e41720d4ca890956540c15d8a0b15a212040d48be306ca0a7c4f782bd131608bc0ee82b90f7a29ca15eca89035207d415d8a0b15a252a452e8413105d0aee5688a890d621aac1af8359145e1d8c52282dd094e0aec15e88bf07e61d744a78953111a206419993a301d60b140d482250b110b16544824d11961fec06f919905f2411a15ec3590d621aac3b186a306be1d1c522875d0fee488a15dc359148a1d741ac8a4513de03e400c801f020e0d7c51782dd0d621aac3b186a30e8e2a241268b9720fa41ac11588bf05f2) (ReplayFast.packedGroup 6 0x335a2b6c6cf0f5515a63298e488ac348f4a6493370c4a16122a7c41d11111536a9282570a8f43e426e90ec87c710a41f140758f0601d227fc3711fa10a3ea44828f00f24b5a274c0f905e9139e26e90d289cb119cab884ba89c703e4267c75d0145011e32d8fd3099e011c2608315015e457226dd0ef0ba1134e00c94b8828b1d742d892d2826f19ac25e84950fe6051409b44798846557a234c75d24ed1156255847d23f9112e2d8875d1d790fce47f8908879712dc0f49239246a0f2c41143e3891e0dc46da83a0878f0dc42158dac878312040a443ad80d6121426688b11096194c74486dd0b2e4c6438f80a9299a1e1a1d0c857129636e4a21837b8f3205b4233406b8b5201ac326837b09d2139c0f3887286f701ac2d4864d03ce08e41e0837b07420eb21bdc3c1097a0f0403585a90c9a079c27484e7298a0dec1e3894b296a484453686070ad10f1e1bd85a909d2139c03594c5129648441e0823712da52ec4c0437b80d616a4326837a878301ac2d4822d13e10eb62698a38874313a427385a900d653144768237047225cc3d9807f0c0e05b454083e314cd0e46115801a86eb0b7412b95211295082e23f822b02fe1c320e5c5cb06e905f609e841d24c5059636886cf10d9042610594ad08b6116406b80cf0b8d039652080df0cca03940a5854c81cf19b42e2866103da088491f85eb034211a4a1940a385ba01ba035c06b138a16a407381cb01460594084817d27f6259a0bec16514820424270897a8213290432584e909ce05f41c881e90212189c49c820b08f2127424987d7143a1cd453d439194820f020bec193296a52dc0be846308b217320b2c3910cc2183c0a9816512e604244b083998cda15bc11083f30bd50e4632584e909ce4a6c1c881e90c4e24e42a394650c1e54bc4b340a38396028c32583ad0723192c27184e725360e64ae580bb01ba035c1c84399a536192c27184e72b5202ec02380dd0723033c10a86008147192c1d681cb014608ec6fc89dd149a52ec0c08a668147198432583ad039613a427388730896028cae289dd0cda0e4453d80df0a8217aa1c8c7352a5e28720e5c1cb154a19842d88dff27d2289a0e5c64b197a260494d85891502126411d85d914ad039e03589c50b52039c56285ed13020e642d8930b026a059c1c88a5681cf17b42d489c501ce072c00883a10cce1f2c0f684e309ca4c6c94985df10da177488d80b30bed0e861d0823113190e8694980bb09c6139c94d89e30c92136a0e5c9c501ce0b144fb85610bda264c2d486490759039e2f685a9138a0f1c54789930476039c55a86490741039e11d84ab01ce04d40b3815302ca298423d83e7082a22bc45988b724ee48e442288db039619ec0b6854f13ee19b42b7822081cf08ec073860d14662a842d98788878f17b42d489c50bfa0f1ca5184ab09c6139c22a84ff0c9219cc48088d70ada1cb430ac5df10d913fe4bd823b0cf6242c29b881907ce294222ac5b10b66183454a43a188460e821e3c5ed0bfa04d42d489c512e60f1c53d85b10a6e29341c8c41d0c92138c27484e70ce623fc48086271122235c22584550ada13fc1c843c78abe0f1a2fed30b138917b64e2806b0c1e13445624575832652d4a5b846308b215d40be85cd899e035c31581330add15d60ab814b0add14de2e286610c1a1e4ca1a81670b9221ec2f240118cda1e7425e92932616004411143f3819e06821e0c6610c9654bc10480bb0c290eb627484e703d208c44394387a44a5192162c66d058904562e6819b02a22f02084c64b07e501ae1bd8109075a26fc0358649078104262f6806b075a525c0ad891109a24af410594ad08b6116406b80cf0b8e042408a8ab50c922b3a08ac3ad0c96193c555410981760eb427184e909ce04245678aab13d628ac0f487350c4e23542ba4109817613a4273838703d204241f9862711aa17f2084c5e7151e08cc29b8a770c6206540f18109022906560c58195057904565198a61022a027c4ff811d04ae283a318c3fd07410e1e1c389f68b8f3d642b7826b043d11762b785c6870f02ec06b80cf01ba185413587b308ba288c51d838705ba1d743d6806f27e229a222ec4e308ba284c47a87eb25a1117627184e708b9185627184e70c03274422e89e28bfb138c2738a1d0c6229ea2f6ccbd00d5153610684590ade087c2f5818f0a9a09aa2b7c10101fa009a29bc4e909ca14da035c06b12b60eb44c3837b0c96264c32494a312f513d622884c10cc2087c91f81990c6a0af414185d288a30404a5843f389d2139c0f4823310e501ae03589c4870f13a427285ed070e4a7422894a6874313a427386770ade23fc225862683f70ff455c406b874205e40ba85a903f613d40b689dd14ce130410f806b151e54bc08080fd0a8228741278a7b07e64fa2035c4a1261601ac12e45f58c9617be408928e8bb311ec20a856f89d2139c055845110e507ee249937902ea138c273929b03f6278c3308649253202ec26dc4db0ade19ca0fdc16d25ae01ac0fd456f920a15ba035c07700d6138c27285ef037617622f7c4e309ca17747ef45d98bba446a1d0c5a9138a176427284e90bde4a7448188ed247a235c2fa823b0c0217f41d0864906f517f694d84e509d217bc94e894d0c2a278c949930b019e093c08094b10bf9185694980bb2616128433384e509d2)))) (q (q (ReplayFast.packedGroup 6 0x34f452d8cd48e432ccc5b88721261d1d1660b9543188a129cacf4731869a310c6d0842309521bce32587808d770f1405086f30e6212a468486bb261e48e4457853707ce34ea398c3c50e13006c59946f3878a111c621467588fa188a223c0a1078a111c33a8239047652ec5728b4f01c62d040c08b708ceb111c1e280a10cde1fe433a86e72a6a135a373c48108fe2fba223c3c501421b9c11c823b088e2b92373c3c5088e02845b786bb9a122fb421184a70d6f193423f80aa821b16c42d98d6c8143028435d86e70d761adc05094bb021a08dc2d88d7d17ae352407181811a4511d623a894a8d77028435b95410b6209fc67946b781421adc35d86e7821a08c42d88c2e8d771adc1e28c2f003633ca35bc6b7078a2d6c11b844717ad1ade1e28cf3096a111c3ae8bd708f3193497d4251893609443f143c58b620282173c5b11af504362d88b5a8143043417386b70142571468a4123882a11ec93b40a181421bcc35b40a182461adc173810d16661924050853716550e0e3268649176d048e2f3810d05ce1adc091847909522ccc4b48adb0c9254fc33c838311fe240448592391096206410b922f2aaa1c6408f805f078a00cc05f86ba82471adc1738123021a11e457946b799f20b9e173810d08f2048c08686b70c92006c61746b7821a1ada173c6e70246043400d839915f50b9617282e70ab91c0e6a89465196d172e5ad93111a91112e41e8008870f2d6c5b18665163d07eeabb8bca824707ec1c3810d0246112c6858b3309561d12225c44b0e0619e4325845519a9112e35b81a3aa5e54d2091c1fb070e04340918399089619246d5890b1032172c24086650eae3284255953f07ce132c26081a30f32388464f45cb994e12ac23e873c88972c643328b38824704341c381fb2a5e179c1cc81230c9236ac485881908962ef43848481095654fc1f384cb0982068c3cc8e21175d112e324844b1b55048e3248adb12d22ce40f385571d7a54fc6d587530eb223fc4808627109648f43b7922f2992048c39885ca8e8b120439ec4232b311c265de8757176107ee22381fa8de7043423c44eb894e4f0a0fdc387021a13ac0958b33176e19342558679105223fc4858ce3246a20640fd412b82564b42377c47d095639ea275c387021a19246d58399166e2eec225c42309d50e66324844a870f0e1caa083988ceb038c3a245cb914e172a1c3c66f070e043433a8cf317ae193435b46758c920e66086867511fe48d4a5d83988dcf2cbc5ad810d0c921ade25a86b6822b11f449d410d8dde08cc11d8115021a2bec57986e7160654bc6fc8af115ea105c0b146e795e6129ca028af108fa4b444a98537103249f457a410d822a19bca5d844701c60dcc21e87f9237a19b42e280e71cb2040408685d2888f19bc1c3c6e702590456377823b047219bc49e8ae515b619b4a5d811515bd058e2408386822b102c25387a5028a4b44075894d12a6088444b881902da111a073c6610cda039c06b85ea81c719b408a80e301ae033c2b781a10441038e336811502c611740d0856f01c51bbe37994bb0dde08c460a8c2f0c921bf625a875d10ee1fba377cb5b165e1bbc57b41638932058c10346f38cde2d8411b82310de62f5c6a48c2f0dce00a409695408de7192443b83998dfa1c22096c66d0f96506c3339293298e02cc09683988dcf1fe433384a1298e4e0c1cc44658f4a2d2a137d2111639038e91f846501c617aa026d1f12412147c8ee404984de013402488e28bf312e46d4416582ca1c4a0fec6f303f9178e37390d48547018c7fb429b8fbe1cf483d41e1a30a178c3f3419d833a078211fd355047e0a8c94b423fa1e60a6c88041d783ae08fc15182a922c108fe11f9190842b12f433681ef0446085405b85f88f5744dc88682a321fd07c60f892ce8f13192c3248b7081ab009c06a80b88f0f192c3248d0a8f03120405541fb88fe1e04278944d0982068c0fd4781a80633a23bfc663053d1da62ab85b10b4d1d8e25580aa8ebf192c3268bde8e8b52ec21e837322311cde89491370a3e149c88e80451f751c9e39387370a3e26d239bd12b0a5a3ee2393d11b223e149c7db4725887a0dcc8014721a4720fca1b9c72506e61c82392c3730846105c59d47219696107468b4717882231c2388c37107f51c2e25583e68bab17542c747098fde1d749088ce68e0f3fc41ef8dd1239d1c0625586fd896a560a1c5c38b1c21038e31680b8815b065c05640d581aa038a37dc46525fe0a1a1fac7a507e91bde20793fe8d8b19bc36246ef896603e40a2469f8b6619ca198c75d06624b42095d2f90cf503ee095888110da1a7c07d46e7836e4292370cf7911fd1b56145883e8da3110c7bc46c18846105c5a146bf8986144a35ec47f0fb90e06441847b094e0b741c093a881c7038c013425b88fe11ec5e2425984b2096c2d44185830a1aee9d380088d6b19343248be88d631d3c84546ab8f4a352a351c7a51ac91a663248d9a84071214101468d8d3e3b32340c40b23c919c624e90a08b5316a42e546658c9619e494f94648c63060467546258f4a32e2187cbb9179e09cc5cc4307860e0c3c23b46018f4a57d2035c06b0f0d13ee03584fa8bfb01ac3bf45ed80d65332004c06b00111766035880c8b9b01ac40045cb80d623a22e3c06b0d3116a6035880a84db09b4537458586aa) (q (ReplayFast.packedGroup 6 0x19bc3a58353070e19dc94f821486a7335c6d2873515590d3e1a783530a6e14e411b8bdc8a73192433b88ff246a386c6a786490cee240442581ef17ba39246e587c31a52330c67c88430c6e1a1a29bc537046e14e229bc5370a731f0c1ad8bba8a6f192433b89011096372c1ad83610f8632921a7c0111afe00441a78011046e2fc21a7cbf1069e23fc480923510964b446e585851a190d4e008864906a611b66bf838718690d4e3248353070e11b4299c237171d11b61a98649070e16c41b0853886a70044236864906b619dc47f9235034a4beca3f835288db08dc1188b8a88cb1e8c2a741fb9c3607ea137c2dd04dd103670d92b117610fe64a885b118590fc635380c8870f12dc3a24353896a30620fdd2b1182507863d19586833b12cc3a24011802207ec5b74011802201fc1a981e103f606742118387280a0fc423e847b0a6e32b21f8c3f10476132c4579239188608ec988830c87e312942548c26833b19bc00881e10fbe0e1ca028353047607ec669847d084614cc621819d115d0e1e1a981fb100a1e1c1c3823b0e610e1e1a984ab04761cf21a9c7df03f635ea17ec47f0c9a12a433b80ab07f20c12171ce491a45078600881fb0fbe078408293670cde0bf41ab83f083c31f7c337801103f60bf43fe838703c20b8c47b872485c707843ef866f0ffa00440fd82fd0f6a0b8c1a988af11fe19dc3268bd711ee20ba1a9c0110fbe19bc0fd82fd0f6a1ff40f084bf096e48e491a8219042e36e43f780eb02da1e643a894d924f60cdc20642e3897e0b8c1a9840c83c312dc3ef866f0ffa00440fd82fd2a6a19dc47f890b08ca48e491a88190432085c6dc87ef01d605b43cc875129b21fac8bb83fd1af61c640f044659216206447f92390fbe07ec2e586e70e990fc61f8864d17ae2f345d28423088f11f47c043f18cee242c40c94bd1a920fc45e64387888e30ba17ec07f08d909be12b82fc803f1074241801e83f707ec3368687002107ee0fd8b0104de08cc0fd87df16c109be0fd834d100a07ec2e488ff246a36e448588191202212c3ef80110cde0e1c1cf819d08ca09ba1cfcb271b962baa1c3c5c91216206432483871c4a0e7a2e4c649069a19e2232ce2508c90e7e25b80110cf21f94480890b247a20641ab8387073e2ca22bbc4bf26bd103675c889b0fd5083e23e8c0483f7103411d834f081a08ec4858819041e07ec00885770dde50146074577847619241ab84ab0cea08ecae18c10881b083c3ef8c34841f19241188677041e08c447f923926220c340fd420f881a083c1188576841f07ec10787df046217241a746658ffa0946333941b074e09422e4c0110cde08c447f819da46a48e425087cb097e07b41ab9443283a51fc6dc87fd06b205b407587510f32506c248927b0dae0a2419b92c90e920ddc39182bd0172093c0ce420f8fbe08c4008835705ce361c3328cc2833b19840ce82bd041e172422d86d083f71f7c4e08805101a07ec401480d900a1f7c40689c110070d3c4e0890110962e142118802905f12a41f388119c4a2e7a406c011097e20143ef89c10cde1ff420688ff1202242c425881910160dc41ac880d17ba12a422293c3083e2e4a406c80d1b961c64661480d87fa3de2405c3590fd520161ab801083f7270432486771202212ca9181fb084619240d486771202242c425881903f613c4299847d1741200e4e086490cee2404485884b10322e1425584cb09de200623e8b7c8fd7110c88c86df8dbe10649cc47df86b600423eec4932b524e0c15e440d84620d3a050c0a115f608b457240a1846e08c45c44021895a5212008c7dd16de008411b80a10fbe1f74206801117d9103601082370fbe0284a5d87dd0cde2fb407187f5081a56123f4c0f900dd1f7e3ef87dd16dd1f7e3ee80210462310a3eec7c300421f7405045d1817617423eecb37046e08c45dd82c518391f6655194648f8719243ddc5b10df91cde43b87e8887f16c4014440d86c610fa194cdcb018a213a132c40d065102de25a95268043008468492d112a2236c33d860d0b6d00862d88020816703ac0a24021816e02cc3378020842b3134a328c0e80431fd401040b7816e02cc06c41658f2a05a4132412b964e51945bc40b78cde16fc89f40b38c1a028424a87cb0c9219bc2d885bf0eca197c2e280b70f7604ac0f68dff2636013c949913b223a177c7a6886d074e02cc0b285f71bdd04ae095867b11fe48d491c8bbb183a1f0c52994431b720dec67240b78eca07bc25e866d0c8a1e741118215227602dc3018f4d0aba1cdc34e90408f9f10746c545398c9219e4480884b181e372c5c740218eca44fc8a88539022200823ddc7bb11fe0d3a3e1cc1d0f7b06a467647bba46a4b4459b47a782221e723c3c47d090233521fcc1b907f10786ae28bee809f013c0f040d5850e03520a2c4b502891d86258937c841712bc1054759853a1d821a7c6491b55019e033834e82fb12140be439589720e5218ac4c1062900962f380248eaf08c448442bf84761c2a01cc2bf00710a0625f82808ea712b4a10470d89521c321a7c6f5069d1d1611887a689df08e42774721846a2e1a35dc0eb00dd111e2858b88878b36f44a940a18142111c1e286bb047608cc57d46bb8d760f1422380a10e8a12a439087530f0e567c685475389524c3c91c88af07ce13ac3a684810dce) (ReplayFast.packedGroup 6 0x1d9401a44f189a2336c2788bf48ad717042f845538456312a2a7c4a91b4e193c23e94c9128a206426c835919310dfe0f482dd094e193c23e81630dba53240e8822b127225045fa8823110a0dfc2b98d43017651ea0a6c14d02ba009a105c40b04151536a6984cb094e306a29cc42118d9092e124824b104513c6688844d1b0502363c18487011901d65bb860b00e9041e1ad8b36815f19643f9868a80eb01d41b0807516ee02bc8e1813716de2dcc5938b79166e12d427d40af80ea2ddc5b784f1015e2dcc580853916f102be1ad8dd301020e9c36b87490d5a1ec43b28b731602569c59b87a30eba03e482290832af602bc08344f18ad637e45bc84f1127248d45b99445160114e625b8b2709f725549cb44f18c9e51949478b1a87031cd41c0946489b310842644475a5de51921c0ce7f12810616a3e893880eb2dbc5b08b77030a01d41c091c317c62bac59b847f0eba4b444a78953102a206423a8b73297613645aa447589e2185c5b4438197c613ec580407596ee11d41c08b6123862cdc5b787d10256129c5b78b270e6a193c4a088850ae601d4ad3438196f2470c5938b3705ba2d84253847d16de14e457595a703ce1944968875d1296254c037884b1106202440c80eb040a0bec1b38115044a04d41c0825507fa0ebc5a34539a3862c9c59b8b6103ea144c260806d0afd01d603a94c9168e250424c88851e223f4a23acb770a722cdc5938b6108fa12ac23a8953103213242108359162d11d65b084ab08e914e658084e3164d14de3ae87e889f72d841158aea89eb0fd43f844f18aae16bc2d243f5929e22344a6889707e9127659687ad166903cea5d8136817f19442558553018602fc27886b9115e48e491a92b101e50e4e933839286a712149bf4185830a2dda194c371076d06161a9818506c2374c3968b6f164e0d6c59b82dd093a2bac2448328893b2cdc59382c3024e2c020c2c18516c212ac24e923508eb4e5c23a449d8956545c593418586ae0d7c59b8b61162e1a5c7ba40f3a88650746dc811f01e61e940c2435396ee2dbc1a9836116f22c9c09583dd12722bac91a82c31602511423ac60b16e5116e58e827316090dee08f84fa86a70d4c5b78b6116ee2de4255864f17c61e5c593435386f62dbc5bb8b6109562bac5bc8353160213048e1915d166e03ac2ab92d10eba11d4456437b96c22de45bb8b550c162dcc3d6949c86a72de457583dd00362c9c1ab8b3685c7129435b416788fa250a050c2150022127405082e306a608ec11b8d771a922f5c201930b02ce348a1a9c215002236646af834f89621eb41a7862110410b8e10a80a105c608ec11b823117ae097461742e381420b8c24e866f0ffa2662171c5370142127410a80110cde1ff447b82e30c9a0dec5eb42e38cee116c95082e285ab00446cc40a1842a028416a854f042a00442bb42d58022085405083f11b31028629b80a106a6085416a43878cbe1e4ca3342d597da14e43bc40a18142085462182311efd0286050849d092a08540088c3f046250141b18ccf191a10946fc854d1a6d028610a80a118862fb432683868143085405080110d6a30fc16a8be8893b127410a801109ea153c2bbcd991abe100c6fc8d3a89eb085424e84f504ba153e11b8bec893b004410a854f0c96366ca9a84f51bf212722a7c54f042a35ecae28da08a9f08540088d990cee14e647f923525620d6c68444f5842a13d43258da089eb085427a8537802208546cc44f5870e310a257c4af0f52246224ecd3d04ba100c6b0434f9c3605e41a7445b8d5214e469b437b8e3a2f0a186c23b0a150b8e1718bd685ab12dca5e8dc310420c146ae837b1a6d097622884f501fa09742e9824f08b6035c15e8279282d0ae60859292850f0ba42bb4283820a1a1c22887b30c5218d40cc828305710a0606e849d25ee0b5410384510c5e05441438e80842b085411d86490d52161410a8011050208ec32485c904761924377823b0c4a18ea140c537042a08ec008830d0b9614dc10a801106e2126411d84ab0cea1b4425f81ed27a6131433786650476192433b8901247a18ec3cc84ab0a9e0a049e184ab0476315466c841f0f01153e2a78ca28da34f0c651467589d6335a186c23b0c9219d42e484ab0476192431d86770f322404425830d05021b449e18ba68da313c46e5841f18a919d611d83988b0b161410a823b0c92004435494050476142c5f845cb8c9217222c2c21500221614324823b0d51172645b88db0ced1616255823b0a16570ca978bf28a6f085411d8649002214dc35485850c9208ec28584d7178a11f4a028cae8a6f085411d864900221aa4255823b0a6e161611d86490a7311ec26b4537ab863502236d04b10d90d3e3d6944a861b328c6e58bb8842b0d3c008821508da0c346bf84031bf234a2236c215069e004423682e708a21f0c67c87b306ae066466182bd27d24a4c6c3446d8c9211b210ac34f0a6e0854118834f06a614e22a7d4651a1d14e61ad87c3183908561a7821506a614de18684678c9210fa1a9c4510fb9085600882150c920c3425883530f5a20821a9c6490352311a10ac36106b619240088215252602ec1a9838703c230721a9cc471576335c68681e9096e0b74ac395492a7219dc97d879902da05bc0b880ed12021d543ad8467110634fc24193a905f61dc412c42158c92))) (q (ReplayFast.packedGroup 6 0xd0c0db8d9c868701246d341b78c9e0d0ca978bf4835f0124177874b281606bc1ad81b71a860124177940b0e96095c3fa9194836f0a64134938729e210da0d7c04905de502c3a58299017e1fec0d981eb238a10e40db919504ae351469c8d27035e0f96327956a836f0a6481e90af13fe42c490d8ffd036e0a9487183e5235110de14c90af13fe41a490b8ff9054a46921f3cfed1fea147c7f2439399820e4c6bc400f801e002c0d843d380e64ba471e428d9b0608bc62541eb851a07ac63e439399ee361416e81d086ff34442a68c4a865b0d7c3a5428d8832107c693404980920d84024958d05190caea448ec902350a36024836126ba0a3217dc1ad0e9d0a36146836100910b96172864485eb11ec1c983e6851b360c14684ab05ea36746a185fd17e90a3602483610092563405f418da96e06342b7413384d618ac31482230442118c080856f051a04ca17ad40500910b8621b91cc813f078c04f9412855f102c15742b9845e049a157c7a504ed053e1bb814f282d09de9d28718848303ac26741eb882a31b20a1c2bb0ce904b644684b5293d01260968d830e2a012417a8c991ad212c43d2875d09e9012638a8049025a174c6c140499a86336c0968d83009206cc38a8c992a3a106c2cc82b91ad20da40a18d1103d6312c6e787b31062368a0f5c36909621e9420d8483158e07a46dc937f1296253417082df1122225c1c7838d07a60f443c2813500ca09dc1bf930b17e9050e1b487a50836120c16e82730dee0cb444a88990482220c44880b710fe218417d838d03ce07ac15792e10056050a15cc5991a861c5464c841b2a3a04b46c18049092a336c218835b1a220b742698c4b05723444a598d110426430c0cb8da30f4645ac2f0938122d20cac8ac45999a861c5464c841b2a3a04b46c18049092a0ae487684311ad2100417ac35b1a2101266a1812d1b062ddc20e8715193201246b487a509620da41ad93ef1a2101260968d8306b6012215cc65f28d901260968d8316ee350c20e87150092336c68882dd0972547424a859909be1f843b2875d0572312ca5d8da30f460bd48cb80eb07d24b5a15cc22901f22fd415c906a8b3304b46c18cdb1a220b7425c951d092a13743b2875d00de45a407580f928da4c0c62540499a22547424a80490fc21d943ae90f48093547464c8d4319b613742cc90ed00922fd238ac12d06c6360a377c94b10120d9c6d844bb88520dc4aa9871527be1be425d46e785ba0d4a36ec425008511ce23987ec8da352e4218810f05f119963538d630001174e1b88429070d166626e8664888f0dc42148363070d04b666d847d0b32174c6b4812d189601fc6d183591932101c312412d8ba635a4205812d1b3a336c2e98d6929462fd411584468ba716640968d9d0ba6181c08294a316ee4d9c5fa86ff1b45174e2cc84bf0956336c23e812d1b3a312c2e994a317ea08ac3688371085a3de41e388af09b23262368cc4b025a36742e98d4329462fd4115871d0c1e368a2e9c599098a4d746258b77045e1b422ccccdb1a220b7423e812d1b3a166462585d316ee528c5fa823508a9166666d8d11094e04b46ce94a317ea08aca8b812d1b3a528c5fa822b0b32344236bc6630f2605a428193148ccb04f412b866521151b460d984c50d7b1ff440546bb89364aa2354c8c908ae1652320c10529721902340c799015919d62c885930a06156c01341cb8f1a072a333c88f27290bae17581dc8ccb40f48764641882e2d1229cc4170a7118ee21186408b0b1d043bf425185ba13ac45a9470825b13142af80bf036609442c28b5f19b635a462587fd0f4a18ec248812d26161a9c48a91cc8b0b0944262855f017e1614625825d0c772fd432880c50e41161626287fd04a2157c05f8c0d095609745d48651105223dc6584251898a157c05f822f04a2548c6b442518b0a12a4262855f017e08bc3fe8cdb1a86108c22a849b06e2371c6888bf5097e07b49e982508b0b1614262855f017e0df43fe822f0366131440540498942199ca3580488bfb1944414458588f613142af80bf082a08bc68882110a9b1ddc2a643fb8f46489c958429385260fea29ac8910a6915de07e809f0a9f05340f145359162045227fc48107fe1584a1e40bf817e36721dfc6bb29710dfe2f685c70bfa0db41c740bf9b0602fc03a837f077e369c625864f0dc6181c1ab8da31ad2502c29a8e1a877f0dfc05f87fb00ea369c6258d1109020efc1af8c9909fe1e2a1dfcda70c9e1204255874b2816336c7c194c902c60b7449c84d3104648d46b483bf1c36438c0c98da281ab03742b7845d031e03521bfc0bf06fe0d5ca05854f19b50dfe05f87fb00ea34441bf952f17ea08ac2bb437f9b4e502c1bf8cda8aa706540f140bf817e360a278c09f08660be205fc0750b0a13c464c8553084202fa2a9c35709e102fea028bf508fe326468880bf189624ec40b88af1b461d4ca5d8d68817f2b1c11580be89e3326466d84f109a2154c5fa46258956490a2a9c47d095621a421094570456368c3718c4a89e313442788bf489ff0ff420384131ad2350c26084fe89e3336c68882dd08fa13c42e985528b971f6c516458580ea16141ac835f0b9613448378c4b1a22336c16e85d38956134c3408d688b9708ac2688bf48b0b0d642c280748b4b194435e458586be13c22bbcd110ae7) (q (ReplayFast.packedGroup 6 0x186c34f8cf0816700840368ce5016606360508b36816733e40598b37155212f433787f506c22eec24784df085207bc11b8ebb0a3e19b41b587a704464bfc32e8fb3033615643a3814281672cdc5548361177608dc1b1848f286a23dc059851f06e210a42e540b38f9607bc059406f996634eca328d4680430e7c1b0806f073e0634968894f111a1d7465982dd06c60efc63780211a3d06361cf806f07924a6c0c643c9978e4b444a888db0ef22d1a1cfc06f00da34a20a9c5891482037c22c825d0a82054c10f925f02350e4e42880a0838b178c0e281bf211106e67d78fdd03723e921c1c59b0be50dae32e8fb30b8a1e542808eef28761792147c39f16dd01be036806f06d604040b684bd08260d8c1478435091e137c6e7866f096a1fd41c187a30fda253494e812582c21e4c32f9435076a04942b585e487071a9c3b281a50d4646ac6b28273192d040621a92d701fa0404087854e84ff09fc5d3436b8cde1ff420987650c1e1a9c187c44d05971e8c35542b18b662f520c9c8ff120248d491e8e1b0e063522037c06d00de064c6fc836305620d842e9875d25a2253c4468bab059600842bf42cb86c62e72158c4bd091e19bc3fa84df08524b444a7888d09ea1d741b084b50f3a03ac9ca8baa84ff0c3ca964193832637e4570419381422aa45ee406f8c9a09fc0c9850b06c64b444a888db129e22344a6929d0eba12d41b08673162e2c9c010952d05ba01bc5aa82710b3a52ec3788b7302da562213fc06d03262d843ae92d112a6253c44684b5097a0d8c24781e70cde1fd43b2836109be10a414791ad08b6122416e9395115603ac3ce86a724560f245aa41a3a47a212c246859726321f5c05d81350e5a15ea0c9c23702bb193413f40b38cda0f543ce816902aa15ba036c15d19ca05740598193034601b42688bc68347064c059815d01ca2f1a0c9c4c50cde1ff411c8572816705741b580b3031b02845a340b3831a528c5e3406d81661d740368193034603545e18bc50b620f620c9ccaf195a1e8c324841880db129c16e806d077e348468c84fb1a350636253819310a2063411d8b1b00da097459d418d894e570c0c6419395ba2f2411d95c2816715d4a5b80b3178503569fd8dff0ce2052c31680d4831b115465a415d872606340ae819302660e0c5db8133082610fc5d8419382ba06340508df915b505760c68193082608e40ae41938472004405082cb1669063655482b1082606345d884c50cde064c9ae8bbc832748444a888db0c96186c34f8bb4831b08e4158841302bb12ac28f8193031a02640ae81e307fa1ada28fc6a70c020002158c2b1098a142e337935c85632aa42858adb04760ac2285c4c50cde1ff447b82390a16571459c44379c3633b21eac66307a90e4e21b84c50cde1ff41c984130266183c27ac6a70eca11e4269c7650d4e553c0d2922a88f31e8c226c75d245510de11c83930826183c35383ad000110662d88736882713041b894b9085a06447e884510aed0e4e262866f26ba0e4a1d6c7a30d450e4e1c983ad014237e457543ad847257141d64393872621441b58aeb06d60e4c42884a70476570c5fb4393882602841c9441395520dac5758fc9047648621b5c23906d50e4e2538011072637e45728aed15b213ec5734393847257141c943e58472008a1eac793286a17141ea92ae875b02845bc439396e21134594437f88fa4e2a1b5c4a70eba11e21a1c7fb0ae504ce92a947b01ae033c09942cb8d0a274a158d5c5177909d633b945511fd07ae3c187c7125a24bc475923d281106be259940e830b52b40ad855281ef0b2c0a782ba81e3124ca9240bf817e350a066d39f0d5102fe066835b04ea53c41b180bf25360d840248ac719b6369ca8e8d1119322fd424182dd03ce12d4968934500de252c4a6894f03d603c407b8883030a4ea443e888d08324e2c397873306da0dac0d780c10b5109d6066835b06c2336c68884e3189503360668d82830b121c3e940cd9a8601246d380cd06be14e4066835703090336066827506b20ac420a864118f10ac603f847b1b4618946b4860704ba2ddc3478bf484eb03340c283ff082a07ae66d8d1116ee35a40dbc2dd09a5061623d878b1a21033605f80cd06b206dc0c28275082a32f45bb418588f63c6426688b104ea49745fa40cd817e06dc2558185019a0d5c13a4185817e06dc1b284ab08f602fc26688af116222440c281eb246a54746258783242232f41c78d6908860d9c146c4bf1ef10616255847b030a02fa0f5c4ab08f613344579235247222c49fe817718962fd419a94431b7251fc02f86eb0759033623d80bf08262144066418583d6104c0c280cc84eb11ec1bf41b798960a341158b77197a2fd2073c54101cd03360668b9b29e613320d7c275065e1b941584185997a2c5205fc1af017e0d8c64c40bf9a86012405f81af030a0d5c1ac940b18ae326c63e8c8f03d6120c1f2418580921fec05f81af19320d7c196940b1f0606dc20a8cc11af233dc6c283930906519416e84b5030906de024940b036e33446cf8d790f0e341c255945105ba158445841b7809206dc6c28d1303561e2a0dbc04928160d0a0d7c1af036e0d8466d41b79a860a6405f81eb035e01240db8357281633746688cc1090e0f920dbc299036e0d921a1c4870c9e1f5c4a2881928a2360a0dbc0bf1b06) (ReplayFast.packedGroup 6 0x3fc8a295b50a7a05ac89a8341051d0a262208017223206fc86040ff86b23ae40cf82a50556446488390f905120ad2069c59d226902e617480ff0ab6034c05c42b38d361a742c242a9a26a0a3e2d19150840319343248ae4838b2d342ee83b483730cdc178419f85520ab487c8fc5022615f20b4c1c5037105762d98706814f179c1f8403d86fa00540828df9052e23dc01e837d002a0d5c147403d852e05742f3837d002a0c84053829915d2146c27e9127007a43e415982c9058e441c8a28fc5113e49d418e40a786fa005426180a7043d0596244864d040102ce3148633098607bc0b481650bca014c3a3839b27a5029e14b815d0bce0df400a866f11ee029c0cf819906ae0aec05985b915d102ce059861e814f197414b815d0bce0df400a84c3035a0d6c220923f15d2446431a851b09fa16e4989858d224e044c0538fc521f20a9c01e40b3816601ec0aa434fa0ba3f1402b93e720450a3e0508789069a19e4480884b051d0a5e33782150ff905760ae821586fa0d6c00a415d8a1608540ae415589fa4c4c2c892b50ab21a6c3a340b389fa02cc98985910ab21a349f287472b8e1a6c367816902aa0a5c13c925e842b0df403f801482bb35fc25583be81670ba48654023824a0654010801500460d3c6fc815d0166123c33787f50bf208521c3c69f079d0d3e011815d1bf202cc10a837108520d8c1b08386842b08b44688ade82bb008c58040b39bf22702011c2310142008c11b929b171d008e11d82310cde02cc10a8c2e802b008c09281950042057421484b9091e19bc956842906e2123c2f38793286a0ecc1d886db09ca0d8400a8749074e0e5a181c64b0c9a2bb2095c12b16dd05760ae8125032a00846fc8b0115d61934259830502fe2d520fdce7102fe48e447f86770c4212ba0cec48f0bf105760928023032a00847bf80a1091e19bc0ae84b90852067429d92ac833b057421484b90142123c2f3866f255a005621483710972197424787cb286a1e4ca33873b07660ec427285e105661bc49c480152a8a0bb44a4839482bb0d3c614406d91fe48d40fd4023824a0654010815d0a1606745b08df90606129c036802315d90c0e25395c3160506761818393073e067417e83cb8c962fda1cfc43f0cee242c40c84a725d6008c5c8430387261d7c0ce8c3482bb04940ca80210a1637e40ae8b61094e3f2426688af24724c3c580415d9bf20574325864d087e1d7c5d684b32aa255ca0aec19d0cee242c40c9533186904960ae839f032a00840928361188e08b411884b303d2123c5b984350606335c6d28bf11d8e0564a3d8d9901760f52181cc47046208b45b994a509c62e9a092c39f06c20654010839f02ba311c25981e9091e049422684350796335c6d282dd07ba2fc40ac947b01760c0a1e5d4a519ae2fc416e84891b96212442583cb07423592226c55f042a2dca092c021032a0e7c0ae8c47089a366466b929b09662fc432681250ced11360108195073e0574623844d07924a6c5f843d585ba0c0ea32848b0e6a0c0a0aec60f02b90496480884b11fe48e4244919b040202ec092415d82ba0e7c1ea801125360f0a1eac3d502bb183c0ae446ba4c24b420aec39f032a0084008929b02ba116e2998b0082bb004494d815d171d0c0e49c8941104622141b38f47060511360508b6c8707123422483830609111e3bb84ea887f192c3268b90886f188c1f28800883302845b9439f80420e7c20c8239046637e45c74419986a08b41f7cdf917b90f660508b5c873f0e7c1eac01b03290f263268738873f00846238021073e30d4ae28c4c873f00840ca860f002214ec61a839f116e236c306867b0b6630ea1dfd5c31b490e7e25393c3088a108c578419581b23392092c135073d04060ca809e81b30404010812501b23074116949717750366080812501b20d84a4b8bbb194a10d4325933b07ba192c91e957d1a121dec1b181a2824b04040108125077e08cc11c891116fd0efe60a822d1bf22eca092c02102020364092864b036624445218cf9177612a424083f32472203c10c838386f6212c480890886f7017c1bd8200824b571460a40d9820200841c183bf024a307c1168bbd02b2572c06b80d9131104961df8c1d045a529409281ff1761049611694a5086a48443d2894d253a183c5dc817f06c604921dfc3bf086a123c33787f51f560d8c88c8cef081e31921dfc60f03fe147a1cfc435091e085c10c816d01d6078c04f8093013211ac86583ee87070404010839f070608cc1168cfb294a2eca1c1cc15183e08e41c1439f820200841cf83bf0a1633ec68784a904ea191c326925517790efe2858c1e873f183c0804383a94a2dfa080c10119c906a643b9444820300840808b3701424a6c0d481df846208dc5bf41a981424a6c60e839f03be12e41b8842903520e0c5de41dfa536077a1cfc0a106c24a6c22381df83be19343de43838c9a1b8433b41dfaa462ec20d4c7571202192c0d4848f19da0dc42148db5177504060108100833711f44894101831a19bc0598aa919f2307459b82fd177502ce554893c80db192c0ef4021804201b40598ce5082604cc0cd8dcf086a04041b1816d0d4e2eec326836b0eca1e8c21b8c6319da25342078029253a0e0c8e3436b8eca1a9c63081a519d6180420791c6833704cc5d9864d0826339c908895111b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e41ad866f010e1a1c3d9818f031202ca025c04b029a02840448b01009605341be8023007200b4099828302ab028449b41339bf219bc01c87fd0096004401688f702aa04ca06dc2371269027606d85b9013a046a0a6c04b005a00e4554814d02ab08e411d8aea829b2f7411b8b6082670b9c33981931afd012e0aa837d00421ecc0c4818f0d0e021c01c866f009602e4059c2bb26ba063c0a6826b0c6a18a4319850303b217942ca8fd9075602ca025c37d02aa00840168607098652d43d9818f0d0e18a40828133007219bc025816102ca13840d1823917d905960b2819b196d05863a586a702c2071411c8bf30f46031c9248bee838b066c6a841a39a92066e173802882cb08e45d54161975a08e4662404b8ffa126c35d87e3074e4b1c3c6879104a6012c1a841559bf200b401c808901b32e3c11c8c34818311f426c403986fa00e4247843501820364362932e81b3022421a837d06b6049406087d1091e19bc1b18c010bce1fd47d587a30d4e30a420791cc818310d433780c1294a03643fa958481b30304a528089189903061be80c101120554626837d06b6036416e8125086a02245c781e7091212d437792b082ab0df40608089181d03061ad8020811337e4044802d046608b43378211127a0df406080d9024a4ac44a888db0ce6186c15840c18cde08440168233045a24f4060895111b6186c1c340c1a42251146dc8bcb0d022f62044c37d00720224007c37d0cde0d6c09285e7086a123c10887f51f56522c23181611312003c04f40898a160df401c821100db10d43c9943503fe055201cc35b004500b6060837d005a00840368089087e00e2036c015122201b4326808906fa00b40108b8e80db0df40168021011200540ff812500da19da060c9110029022600a8911038a0304044837d005a03643af8447034503061be8015086a123ca4b808902c200b409285e7038a192c326819b06e212e4432861b06c6027c5f39413169a520425d8726811302241be8015122207cca1a872d03fe1e4c24d802d01b212cc0f48161024a179c326828d01820b74275847d04a222bc411825524b503060fd8ba081130df400a891103e607fc01680d9096604942f381b3089219dc18280ed11fe2404485817f2472212c40c816509d62f2c044919b01820a2a0b2c015122207fc0b28ba083e70df400a81ff286a1e4c0168021086a0556830836307ae05520e2c37d005a1ce406c416b89d622d41bf416586fa00b41e480d880730df4016812503c20362016c039002a00b40e2891102ca2df423e816b2b8a2e420b5c015122207fc0a48b8282cb00540fc8359085a082c0f9864d1222071401c802d02ca0f74621816b267505960b28c0283f307cc0e2847f007200b40a481f8841707cc0e28039005a082a0f9c02d0072071400a81ff042a19340f94215aa6e0b8c603420bab8a30420e2c039005a0d6c61a419b97a607ec5f941039b0207ec6a84039802a244401c81ff04160f2c00a8039038a24441ac81ff0336040a105c37d002a24441ac81c5007207fc08181b30c9a19dc7e489011216212c40c82872a96108464e41038346040c5c981658b923dd2081c1a306fa00540d9867703463f2447f8901121648e44258819101e0594aa5842118b500e60e284a905120df400a8911036600e47e48103278622bc45892391096082c2bf8e7117e1082e1438d6b04163692081c1c5002a2444144835906b6040a0b2c4a9048e0fca081c1030cee19345d08165174d040e48588191eea040a0e2c01512220d6c10a81ff0ebe19dc00a81c5042b0a2400a891106b60a3432682150ced0a365e581fb17b10a2e10c821700be047c0a388390b9a29940bf8a7e8513183c00a42878c9612a4a8b8691048f48e40f4821904960dea121c4a90f3d085647f92391a9e39c46bf41f9ab8a30aa0e2c1c511fd07ce24484d6838b0dc4216828c837312ac21b41778cee24040f4848d02ee0e0a0d1c64b0c9a2eb20b5d23d03461dec0b5419f8762000c095416b900e55f45be41659ce2216494e832280c7018c1518fdc80c7018ca55916c80c70a9c031919082570dc49a9812b029905563078161286a1e4c0f183b5001e51e2095c1f3050d04862ed81c4805b005401680878f661a1c31a810501320b5c135402d802a1ecc0ec802d00730d6c285402d86b200541ad866f0ff23f14082905d00ae446430384c3296a1a9c00086870c6e1ecc099821103de0c840d981d3212e00b4090877b025643e4153824300722e740438677103a240441a884b1aa60d3a095d05d07560e6c23b856702360cec42082a8824344643df91548207314462784ed172500e66288a97189d00561be801506ae00e207fc4a904e9034e145871081132f2c0b28cb6807300e404480a10f1219dc480923d0255029e008841881130854285403d814e1a9c0908b5080730a5c044837d002a0d6438d914506b62ba475c8ebb155200f432e85c501a603fc7e281190226067c2be911921f211041238371071200e496483a30bc903fe75c82ad054a0aac88c910721f20cf40dc40d3973a300458b82fd18fd022614b85b9227e0224087853f01a64172044c2970b7244fc01e837d002a23dc27e860d224e0224081810b068e05540fc40899f8a00c428d855f09ee231c413835906b616e482e811b00ae036c35780890512) (ReplayFast.packedGroup 6 0x125432f8093171e30740f382dd06a630a4218836328da300412b841b0c3630ec38d817b22cd02f600780251845026612b841b0a8d024e1ad800880a71934116867711fe48d4a228d3e8013014c661860f001e00940668053028e002426881492a82056c47c8677120248f4a328c371a56040c04c82bd0126061430d84331aea32049cf870f04ae02f20a4d5411a4617bc6be4147828e0524a32894111b21cd4004815b0ba223e20a4c14700a60334012800f0292186c1e7414980fa348a0a3c60f0c36009400480cd00a6051c32483cf0b6a19cc47f923509a230dca228d80828f13446be405f8e6a361a029c05300be0334004800f0292053c32482330b92051c00784a9046632d40ad88f90c1e32bc0fd8ca90de602641fe82bd012606120a7ccad114233520a4c4d10011014e02f8025019a302c324800f180a002426880531821051e25482332a25017e307805e81ff1294acb405f804a11f40668009001e051c0ad84d111f2017c25480ff02925714268878f1a8103fe01280cd0012051c268815b11f2017c00780ff0c96192438e8d3c80bf02ec007954300bd05263258698828f00240668025001e08cc0ad84d111f2550c05d805f828e052402f8c3e8293017c61087a30c11051eaa18c49289e254446d86730b6231120a2c85d0799033665e8008817b1c6c87940998316053a02fc73509b65192004c099019a05140a3864d0cee240442588ff2472003c6948a871986080cac58141027212dc97d88212886507405e805f00121684a6285e90ede22920a3c09917b9051604c80cd045a2f72066c025013230d2059cd8907ba365a04cc0b3019a02643268bab048619ec2d9861b17c9026633b890b1032240442584a9060a0dbc0d98e250132017c0078811142a48bcaaa8033023e051c054844a819b0094066864d171d03360598025037102ce119802501b102ae91c92350aa1026623d891280cb0da41ff937a80a716c46d7402580a6183c0128065013202ac6b286d1026502ae303835b1a95026602981090c1e019435a8025001e096c05994b90c0e11440c880fd0956053c013809905f20ff40558239174e06dc5dc40b3801e357468d8cb9179e12ac20b82391b8d0196012805300ca02cc32680cd028a52e4228819109e21b4407e814f004e026417c83fd0c36043433988ff120648d440987a3272e1f24948870f18b905163268d5f0f7633b2066c60706b6353a059c065004a0424059857f0da22e8c0db8bb28167181c1ad8bca80cb009402984ab03a604240fc84ab0f66181c0b68bcd272e1dd41fc402580a6183c084800f004a1ad42588bf103ce02cc066802106d205240af84050f4a48441a98087129625344a7895102da212c44b881511b64b5c1e880eb00ca063c0a28ca2831f092424280c505be08142f688d30d3e4d8c3b4415f83ce333c3738d048293079c65f86e719e903363d9816d010e0d6c69240b38c1e0424007825b029101b60b68086804b014c012864d0052186c2db4025804a042400780b30212014c012806d00420d8c0ec8bba80db00841dd806d17ad02ce3d9816d06b62efc043c40506d21d82012c0530212003c70d894d112e00940f9406d8c9202ca012c02504721eb43d9816d1176119c5e14053801e014c010808700da183c066819b0c610336007808700da014c01080cd01ef064c95840cd830233b2043c65d249e52e4228819109e218d407e80f7029e0334013815f01325412036c00f00a600840728087031e0714307806d17e5074e326823904e90716072800f00a60084043818f0bce19bc0e2876503a60d8c0ec8d6a831f03946778bbd0c9a48444a888db0d3e186c6814087831e021a0a4c239029107e6ac8802083e7068c010418f801e014c01080e50cde1d940c781f3096a07e46e781a506c61fbc4a5894f111a09fc0f38d65016e100462a41f98c1e074a0f9c18f001e014c3b2802101ca19bc2f386a703a61254302836304d2076465d8c7b0f461d7412b919683b3386c4a581d903ce02dc2008c5883b310045ce41d38d4e1ff4187418f801e014c3b2802101ca19bc26287fd031e183c0d284d3047245420c7c66f098a1ff42f384f504721c72043c00f00a61d94043818f03a6373c0d286a70c020d8c91584dd06d5074e3078cf4831f003c0298ced01ca003c0298bbb0c9a386c4a888db0c3619cc0c4c5b31a01021e01095910c1e3432029c65d0d0e1ecc04380b90c6a063c0c4826b03a60aec281805306b21aa20e2c00f035612ac9688953103224ec26683ff04722f4a0d1c47b0299066e9688193921e252a0b2c2dd08f60ffc29a811512b222c43bd888308d90586a5a84a30d6d05361ff8624826752e4a5d80eb1aee051467a40b3881a25444a988db103219cc05985b1174902ce2d88483176e2f5c5e683ff1275022612b938a80db079c6b386e719b1012e968847d09560ffc486402da5a22eea007c37d001e008c1ad802d1bf2003c025864d0c96142c181823b17bd003e016804b0c8e4954324837d001e54d4044802100da457a044c64724aa183c35a86490c9a0d6c5eb915f0f6605b43ba400f86fa0224010802d0096191c92a864d0c9602cc099806d001e10fa099c66f026502ce33784c5046602ca044c02d00960d6c044864724aa1934325866f016608cc099d35d0ebd02ce9ae8b908113)) (q (ReplayFast.packedGroup 6 0x459202cc08d0042119404680211b8600440498bf717ba2eec24a92d112960d8c4418b9d083a0fec3bd818300b22eac396848304dd024e20a847b0476024c2348bba811b00240328021168e01ee1ab800e80cb01ec008858908b24a6c2f380090a82087c0b681f504ba019203dc08d0bea02f4058835b011a002403d8b36811b004400480cd25360232066c0f10162121406640fb88aa2c9a078c0f101f5049638e8b6281f7002438e8b6081e302c424280bd019b00245bc8495002200241b1835b162e106c59b92b107f6252c3bd888303060164593872d04dd02f60048936816300245754039801219bc49e80391701029ea51801081271de432692a11c9101860118061045a2b72046d4a310a2097405e407b896a4a12008c009002202845b980090142024c1ad8023168e01ec00480a70142051c0468b788073008c1aa8038814f024c1ad8009014e02c4066807b0012028438440cd81620284004864903c22cda058c009002202845b9809306c60024011807b01420f0ca029293017602c45998b4116222c8c958848306e902c6004807b0c9202840ad81a88127024c0508009019a02c400a8b4100221c745b640cd801202c400a80a1168e002403d847b0c9212dc050815b261102c603d8233012701ec00480a116b619240af85b1035101ee00480a1160202c409280090126028403d801515ea2bdc008871d15f9024e04980b1801201ec00880a104ba00f2049c00900f6005405080cd168e00240508b6100120d5c05880a116de00240a78011014219dc480884b1b96024a058c0a115d5024e38e8b2480f702840048093098a05540fa823d10c24a9c580800901422dbc00480a106c2003c058815b06c603c4ad487dd0176045c085811302ca020c96b84f327ee01ec28d871b02b902c625e849303da0d6c1b087cb25264c2c12e80fb08ee02c430a4155812604961ad80cd8012053c0b0818c8127024c1ab800f024a002400880a10cde0334050810d80122c02066c35906ae09743d98439035a056c0b68267168e0334086939b04ae45b4041811725261fea086cb13161a068c5854099898206b2049c009014201840928b01001254bc0aa8365014219bc12e810d012602640bb8185017a12ac3fd832d05ba1cd40b183811f0614540e84185963e068c58e417796b6068c5a7406596e62d84032857e82cb2de42b88b2682c302840ad86fc8133028404c8b32821b0024a97815504ba00440509293261602ec09a810d166a2c940b28b50821b002412e8023002219bc086415581422d82099cb5d04722b9a092c00902a904363fe843d06e61e8ca2940cd964a2c7c0328b1c817b2ca45ab8b6308fa053204cc01101422cbc59c8b19093a56aca3240938022028459a8b5d164a2dd416a84ab16a20b7439a84fe80c3008c0108af480a71d7460e40298eba33e2004c61b0011009605e87e6801300241ab800906c2009494880530c9a00a41168275019a08b46b9818b1a6500a60128c3b02c235ca012c00906ae026409980530c9a00240d9802900c200940ca8125096a05dc1f28d8680c3193433b890b1032240491e94ff24e2361a014c05300120184012802900fa024a014c00900a60184012823900521e0c08695a08267002433787fd0b0e1f44029864d0052018433b88ff120248d44258125096e0c142249445019a04cc0c28d28826748d46dc947f0c9a079c24282032b16092c019813901e9049633b890b103223fc91a8c3529fe513c0928c2280c308e41168c348053014c3268009004a00a433b94bd12162064a7f81331af500a602981f500c208e401481339a9e014c32685b50ce623fc46e94b9026603ac28485570b4d062e326847f082e1d8a0b0c053047200240128485082e1c740b0845f24ed0616326847f122503d62d080f501de189c2ec85e90ede170a06cd51324b2524a06ac2332a7500a62da8649005102661b0800880a700241b08009257a2f74029800906ae2eec04c866f0685014e04c805317da00241ab83991775026600492bd17ba036404c800901aa0d5c5dd87c317d90266004885117ba0024428809901b308cc06c40998abe00244288098825710b4095417b8786116a0afc01107b1050e32e814281ff11ec07f400380060c1a0adc34d00e9053e05082008293181c20941478f1201d2081c1b30029008e1be8022819b0df409240a18366028205ec7cb053502ce2a186b281330184004802506ae121c32587830faa24e4016d2350059018603082391af6024e11c80531b0d01865f68bf700a7563c004402586ae0082004c02500c20024029801b06b63292012c053004a303a030c053004a01841168c0e80c3014c00494971755014e30d805306c60022029c061012603340308093045a014c007866f013234cc12b87f521f2232422b939f207a4384a0680b281330184049822d00a619bc38d87f50e1e4512049c009292e2f945ce8053001e19bc04988c904ce42bc13489ff00161a6c30785170fea0e2a049c00f0012525c5e3871b0179014e0048061001e125432f946d012608b40298099019b08b432684b704ea183c64b40538126183c02940bda92e095c20d8be50e1e459c3078bf10f4621548c74093a92e183c5f28bf10b6606a4284838480c300940668c4d017a0024a4b8b8f0126018460e40cd817a0024a4b8025001e) (q (ReplayFast.packedGroup 6 0x110c0eb81c70fd500fe11a8229186900e65ee822f171d00d642c929d2b1100be845803f0bb64452015c9df27a23ed4887852d221214bc88689df1d263a54959802b20a201dc1dc80350d364b1416c85fb00a202ca015d2b321f63ed4887852d221214bc88689df1d263a54017887510f200ac9de82d9052a061c2ee85810af2404c2fb85071f961bb2017c6e900b609ec71783210eca444a015ce931d2a20ac96d802b21da00bc01c88fb22220bbc2c194ef0db20e9c3a485d700161c8c0f2402bab662d3414a901305de157c01587b88073097c08b9012806b43ec1dc87052bce177400090b507ee1bb40f19322805b3ed487690fb05b200d4884829900720b647da90ed006a442436982990a3614948868111005a41442c185a306be023c88940398dea3ed402e90ed005e3a44045881f103a4b6c3b3827b119a0c84256803920a20444886859b2226507c88886c7264e09849ca83692752222a01cc5a30b3a444c886941f0a8a00b201ac2990a421b3402e802f269900b687691110d8e09149ac901304be219c2ed91150da61c4ca6e86f92226000438f876b0261008e11584ab03ce194ca8b9239246a510ca0e8db928fe17a42d086268043195c71b40158c32004600480be801f12043124009802a003c11c823304760024010801115aa2b9c03f8adb0d2e00540078239002208ec004823315aa0084573802d15ba52ec07f8ade8023005400880210012003c11d802301ce2dca011c0150012003c11d8233160100860048015001e08ec119808d1601003e007835b0071003e0108023001200540078237007200d403240398012005406d800e8043002400a800f046e07d403080210fa208b43268af315460362011c009002a003c11b81f500c20084116808d01ee2bca010c00f0012005411b81f50042008c03f808d06b604ca011c01503ea19bc1ad893c8043003c0048015046e0084011803900cb0d8400a823716aa005411b808d03ea01840f39211010e252c0b6814f166a02dc5924039811a00d6a5d8b72804700540078237001200840468023002207d40f3866f16c62cbc3fe8133096a4b442c394bb129602f45a54021802a07d40bd400f806a0024007806506b6192c00a806d046201ec010803880f701ec036846503362ee4a5d8181176101ee00a806d0336077a036c01515b6066c030406597ba003e0ad806d00ca01fc6bf807b014221440078d2900f60194201825d1a9d01ee0368065001201fc0468b5c80db056c032803519f200445208021090e192c25a875d0fde252c91e87d70e5a01b42d685dd2b6d01b625a875d0fde254446d864b0ce50196004801516c208c461a40598a2224b449792351122518c3f64035806a01941ad807d00f6008402c857f17e201b40a7407d80f652ec02c8bf080f70054004817a80cb2f7401ac15b014e361a016c00900f6008a00ac02d00120052016c02d06b601f401a8065061a34a203ec009168e0196016835b001201941b9807c81b34a3c5814065805a0d6c016803503ce1934242867711fe2404425958b028204e406a8e511216206400480d900ca2a445ae86c109dd0366a7f8af681ab48d491c84b7283a510ca3f8db9049603d201ac02d06b600d2058c22706f100d6004866f006a1af40164035801200d4575407d8cde53a201ac0b100fa00d408180d901aa192c6a340d981b201f401a81031965035606a847d09ad03560ad807d006a040c694407d80fa00d415f88b711b600b405084c5082a19bc05887fb021a03544848c4c821b0974520911906b25342058c0b10069035601a807d082a11eca6988af246a51343cc92770ea200b425480d501d61c340b684c5020619bc3fe84c503661fac88c94d9087901f60ad807c81b3057c01a407d8bea00d4050866f0ffa361c06f84910bbe238a01ac0a70012056c00a80351692571459e403582b600d4004807d095603645bc407d82b600245b18b5d0c1a01f45ac4035801217d4092402d824600b401a810d0042370c5dd402d82b6048c086802102ba0afc458884b1ca2058401688ae82bb058409181b3006a05720b0c12301420434337876502c2528c3fd915101ce06920b0c123014200d408680210806528c67c841509561bcc12e8cee8247002459b803582460434010803502c2370c968895111b619ec5f885b30c1a2f920b0c059021900d601a81232536028201ac123021a008401a816325a2254c40c82bf17b900d63b28123014219bca5187fb0069048e091800925a2254446d86770c9a2baa091c15b024600240b0415381ce054a0b0d2d1078a2d82091c15b00120044a51885116c61154594410d80120584086819515e6048c6e18b7e82470584086800915e606540ad8c1508f610540299276821b058400480231846048c08684b502c2014c3f7894b12462e3a0b1d3931ca1048e004802302c2308c08681610246056c61a41238eba048a086c10d02c3006c0ca81611b86058c00d8bba82c7006c0b0819502b6058c0b2860d02ee1c2c45b88db031219ea0bbc15b19f105960ad819519ea11ec20a81a524ed058e0ca846f19f1058600d8009166d057e42880a082bb06545978dc31765056e94d801082ab4e7c81e8208829f12f418d41478b1224f2078cc2317fe32ca066d2c51f9601dc10f40bd965e2cf4a938b1e8163528c05040938e86) (ReplayFast.packedGroup 6 0x1d42ee85050dbe1bb430586a08373387c0e3419383261c1c1ef81f6836f08d40b141a9892e176ca7785dd052a39a20d1c03f17b900e601f8038833f42d47c492b2833708d42d240978e36025c8a2419586c21fda080c5bb0d1204020c9c707032614ac28e8fea83273f8c29291d083230d7c1b0860f0c3204940c580f70272120440b418f8ade4bd2058c0b103b9061623882e4830318b48c1403b8076228a0bbc60b02c504060a280750c3204020b1cbdd02122fc2080c14500ea08440808087022e51ea080c0e70316193c024819d06c60d6c21a948b01b203dc078846304e60d8408b8f2b02be03fc3a580db018a0b748168101026a547a0accdf901b505160a282291bf2036c3058bf0828b08bc11480e7028a05dc1f787f302b237e425b84fb06c22eaa0accdf917ed051611782291bf22f740ce835b0afe23445dd40e781ce310c0ac8d99030201d47bf80e7188605140c080750452058a073c1591b3206346bd80e7097a470c1b18617019a1d946848c911b121c6c3ae85090e1e47d20b1cdf917d9056630580e6828b060403a8145031a35ec073816d2b7a310c0ba8184828b06346bd806d028a039c3f98da1030201d420e8163030905160ac8c43031e06346bd80e70b561a2c3348d9906b634240a281ae831f19540734159831a35ec073866b0b5605620c6c0e7031a060403a8077030906360c0807501ce1bfc0c2c60b1b31060630c80e6821301dc084810d031a01d42dd94a302a6061458041098302186406d81090265060603b86190301063603b8aea801f1bfc0074185830248840c081850c322baa0c2c181095218640c2806d00ea16ec52085dd2b6e1cb41ce4185a9522aa403a418181b60434488817980da01240ad84a9197a54bc073945f01fd01de0078077009204cc31f815a80ef003c03b8be3084605e498581350c761cfc607417988461f1462684ab0f4651dc3c1818880ef1f145c7400f8302003c03b84c103aa144c0c6816d09564e5c478958880ef0604007857f095605e403b87a3272e185c4a68be5253a41d203bc179081206cc3d484a1298e179c35384c51bf24e0c21e856f21a641cc4cc8689275646ec2ce91b2801f06048e1800f1a2a2fdca97825d1bf2337c0c2857e801f13143fb8423030206cc0c78077001e15fa03bd1c30eca097423c8076831f179c35384c103aa14641f491b504ba0636284861717c906060d985e7098a036c024808d0ffe37e412e815b00da15fc21e87830301062e024815a831337e40364187895641320c2c04b00d906063d491cd0ee6472a0bdc41d02c505de02487f482cb0f9c0b285270a4247820b2d1f50a5a474a0abc2cd0cd6196c18f81570ade17aa0b1c7a303d5056632a868a816b07bc740864506721ca405a414386e2067ca1f412f86b603c2091c12b10c9040624488870601035e65287351a11029e16280a681a73fcc0dd90da81230a7404840a7814e034c08092d681a7034c06780d706c24a6c161826b02024dbc314931b02524eac08b804906b61d94004815f0e961eda080c10b01a712f42498207041a18a49b7822301fa004c0ab81ac814f0b0c2498451014e081c106862926de03f41428010814f11441ad8363097a035c15e80dd019e09e4053837705da1ab435287b10525029e25e849303da029c9b78223025e004c23b862f2635029e25e84930c5218dc0f8931a811f0dc4a3d8159147e1264080408d88460492043c13301b608ac092407797761bfc59b4073897e1ebc069406d824601b461180651a8e01f4694806f8c1604da032c12300da308c0378bc705860192037c08d1a52018603b8d3f0f4601b4611806100e6048c03b8d3f0f46021c5a387d111da23ac91e892d00de023c3e4835d18de1c3c30b8d32811f10941ae8c6e80e701b461180771a7e1e8c039929d00c101ce091806d184656f404781991bb601cc49f95110e5a01ea047c12300da308c30b8d332b7a05b403b8d3f1a3e1ea483a929d129a386a046c087168e01dc37f8d3e80f716ec0a1406d824602345e3806d0452023a036c07b024601b40538d29011a1bfc5e340a786c2029a004c00929e10126004804880eb002403a41618012199204bc009012d057e004940a82bb00245a9415b8012369a0a7c0091aad05060048d8c827300246d141338012312a098c0091ae104960048d82824700246a1410d80122dda081c00916cd03fe0048cda81ef002464c40f58012321a078c0091a21039e0048d9c81b700245fa40d9801235a205fc0091b2902f60048d928167002469840a1801233fa046c0091a860284694865b1bfe0234053c21106b633943ae80f0814301dc69f8009014233946a1865b1bfe32cc23e8087168e18f420f835918dd02860048d430cb637fc659808705722d1a046c0091a860234047c619168d0236004808d1966350c32d822f1a5216ac25b808f0d160d6c3348ce51a7e03e43ae81750cce06ba047c0091a8608bc69484b7253634ec0468cb30fe6351c27d806c811b00245f18d4280fb131403e4087801218646a1407d9a5212ac0328c2300ee34fc9cb895110ba55cc03dc015168d01de004860b1a8501960048d291a860194036c60b1a7d01960048d432386339425593970c32254c5a3881908461bfc08a8bc72a5e32ca030c0091a86182c69f95bd0c2e05b483a8d3280a3)))) (q (q (ReplayFast.packedGroup 6 0xbbc55492f71bfe03749fd815101c60a0422e8629049a1bec0ae803b24be4eac8e491ad0236400490183a9074a16fc91491990a361b2c14e834a8017049411a80da800f002c1b0835717c6024c003802100a600a42118445115e48e4ab9860b0349002e1b0835706be06445f18093000e00840058119022216f48ae8f4d0e3600a42608441084600aa005c66b06c20d5c1af819117c6024c0068007004200a400582210446042c08784c1004a110419584230626404c884910d1f6a43ec01f90ec80170d5c00383610016180c0d28be30126008428c80c880170d843358357000e00a41af819117c6024c00680210c2e3d3438d8099001652ec220842306890096006916504da039a010d26f003b08d40144007801a001c31a802101ce024c00386690cd6007401283570eca00bc89d85630aca451c18c901e805f19f400340218b76008200ec36117c60072012c00706ae1d94006867f23d1001e1ab8765001a024c5f1819106be0d84003802f0062477408c8024806300bc00383570eca00340498be306c200c47f281bb21ae00dc28d85252bce474a018c02f000e0d5c3b2800d01262f8c0c8835f06c2043c30b8031008a474c291871b23c1011683191e10a364b7c3018221037100be00383570eca024c5f1835f06c200bc08c8045009a185c01885290a3a01448df9063236101460e181bd00a2516c85690632151014686e906321b101368dc81c3037a42ac86d861728b501160178119000e0d5c3b2800d01262f8c0c8835f06c20114028861700624b7c38d804c80a3184401884410e3652ec904870f038d0116017800706ae1d940498be306be0d8430b80310a521474022906325be01c40ed8603215a06d486e40458e3647d2017c00706ae1d940498be306be0d8401780370a3614a4295871b1fe900fe2b28758805f0d5c5f180930eca001c1b0802f1fe6034c01b851b0a42579c8f840378c2e00c2017c00706ae1d94006809317c606441af8361004b04442de8025005e00c65f282351ae500be38d884102c9009611081c7079e02147d68f9f042600fc5c7400786ae1d94006835f05de448c7568007004a444c017913b023204442de8fbf20b2579c02b912f0a4200c488188a300f20fac1f692f100064e8401b402fa2263ab41af835705de00bc7df852b0062440c95f88a300f20fac1f692f1225e000c9d0805d006f1a4c87a403180620bbc02d82a101161a4c40f90f5254e0c44189901f034e451a012c00d06ae1d9489182ef004a44ec01b802f8226043c017403786ae1d941b0835f03220034003802522763abc75691231f7e110c220942b07b60f84881833f0612016c87a8091203d00963b28024800f00341ab87652246024c17790bd006e001c8894037837e3efc08c8113021e44ec017d01f20b200dc2b280a9019620b446088e12282418c17b400786ae1d9400380258d124542003c3570eca42f48a883570eca44ec006819106be0d8422087f70886182c8918793093e3abc75682ef229a0ccc364831906160c4c80f938d04fa43d40009103000e07f48978fbf0a7e4b7a00ec1b70345003630b80d1003a00340498be303220d7c1b080510226043c02285db059e195430585dd005e1104221802506260a542c99567032900be38d85dd008a029403885db005e125ca1f8067084a03840dc90d1036a428a070c7ab033e443c88585230a95019e0e3806708461c5a033d10d22161674828402f8e360114052807120921b7c08e80e1038e4434887910b21f600bc85a852300ce219a070c71b047e42640dc81b521a10146068809303220d7c1b086550bba176c2e78051052a038422080250885038660486df0dd901462ed85dd003a1954068800d01262f8c0c8835f06c2060c3fb868b00a211040b440d1803a00340498be303220d7c1ab8361119e177430b871b0c16005c35080d10bb60a54282802508861b7c0e940d181c20f4c08d405181a20c4c02840d180a20c4477b829480a31c6c01284430dbe018c0e84025892e0ca200ec00d01262f8c0c8835f06ae0d8408b85bb0b7a0a54344801d0c161c6c35081a90a0a1a6c7a18050803b19f42de85bb0bb61a0c344811702320034049819106be0d842ee82950b9e007418b86d9038a0ed41db8371088100760208169030a249c221400d832219ac0068117022216ec2de915d04420a540ee84c1230a182c0d6400d801a07641b0866b03de19542ed85cf0d161fdc24f8024801b0d7c006801d01a203f40c788cf0235024e1b0835f032201d42dd865701c2024c18985930302459482494350fed06563fb81808133579c9dd81928017002c9628193021e457404c82208127064403a85bb03ae195c070858f0302024c0ca41d7832201d40eb81d983c213e20ebc1d706be509a0ebcbe303220d7c1ab836103b2064403a81e303ca06441af83610882077c0eb41e5832201d41b081e503be11820f2c19100ea16ec0708ef7032201d43a1831703c62f8c1af835706c21fdc0ec81d70886176c1b882c083c7064403a85bb0cae03845f1835f06ae0d8419581e30a1a060423085930c720c2c18b827d03b2018c0228549059d078e0c8807503c30d840efc7f70bb6060a0eec4591f4107665778ad7160e0e4458641d38d3641242ee86ed1e8655bc7e381c713be32220e8c1c7005632220e2c6170886) (q (ReplayFast.packedGroup 6 0x182ca948d9080a3012461d800906b6338407c93390f46182c6974049987601240ce802317ca0f8c00487f3008e2dac7bf860b1b21012602580108043014461d804d0092212491c884b0012109c30580211a5d0146004860b0012212491a8d8f2562470c680404d808e2da2024c04b109a204c44988450012011c0118be500920134040877b00ae04dc6ac93ed00a210140be942916c9015e004884d108a012c024804d01021dec4098849246a011c079805100ae51145b2405780960024426884500920134023881301021dec0798051109248e42138d8e80a32be42888c38809b0024023802317ca2dac6c887cf02da05d4ade8c3c8097182c004404990a62514011927117c9011e30c80bc808b1864004402b81ca054a011c01500460f3c0538d72804700546b98009014e2f8c61d8ccb024e5262010d5230742356200fd2c924f5005600a801f187500560108009002a13148e194bb1e9a1d946ac860f16d21024889843d1f02038c23f8be48043002401085bb002a007c61d802300ea4ed400840238056363a00fc009004216ec00f818c804300240108d9700462da4a39802b8dfe01da011c0090c26363c00a80110e3a07fc03e40218012186424087d1002a00242628b690fee008c3b68d8e802b002430c8045079e002400a84a1008e35646fc8048802b0f3c00a825d1ab100561e7801500a20084015949517ca2f8c026804b0c322c82026d1c30c322cc2015c61916d5008600a8051079e470c11a8be517c60084681804b199900863d284ab009900563d2840b077613143fc8015020608d45f28df9087a00aca304015802a13143fc87a508160eec30780210d4e0b8407a405180a218645b44051846a2f946fc807c809b1e0c239404980922f8c35f8d331996012c680401f803e001c665401f809a014445884b704220f3c02480bf28ca0f7449f8be51126007c9e18130803f19840248df92636525c1b180b3005604d4081801f01e9013602888b110ae252c10883cf096e5114305804d1ade13ac0608cfd06b23212026c211079e4c3c02640518abe08441e7884b247a372c5f2946500a248e445780571bf2134403a8ffb1efe35cc0248211079e006c0264057817e220c10883cf1bf234d424194ff1aea00cc83f80bb06c602246454051a47a51946cb8211079e212c6e58be504220f3c02484d116d2109ca39404d86b6182c67e40339a060d6c6ba402188420a6426284ab009a36440a08a990902014426588af246a195402b8c3900662f940108be31bf21864697815508864a32019c4810956132c457923528fe48e4753870d116248f442593190ca65444403927f0b2e1b0c3be803304ee091c0b8816f01521e8438f85a880af05048e192d119f901460268d91090205042558421079e470c8f28cfc809b108402687cd017d0136255939712a620647ba8619008a2f8c9348816808b2f9411a8b688077403c7cb81bb201900de618822917b1008e3d18423030d00865f08be31991004635393ed0001003e8e18008801b06cc0fa813d0d61002601b806d001e04340088009024a08d40ac4009801a03641b180f706b6002490883f501e10046008800f021a003406c8411001a03640108139004604cc3ce807f06c6522407880f704e620dc87d4023801e0434006952301b1008600685e702c100460c580210249003e008800d01b2003c21a8125094a062c01180db091a0ff4a174023806e0622010c00d07820362007c021025e003c00680d9007604e470d894b247a00840c584b105ba122c23a80e72536036c0f38807101202dc3bd836700da123c9f54021831600ec09c800d01b21eb42588125090251344a5894f12a6223440c802101e2001c07f814d05ba11d408a806d031a3b1c06d81e710120024a764021800e012401d8139001a03643d68125289a252c91e818b008a036ca8887fb01fe057c01181330f6600847e580bd06b2142407b84072369011600680d90f5a51344a5923d06ae014407f403b801a036401d80f1008a0494026835701fe239c028c18b28ca32f40c6404d824a1b8c099800d01b20abc06d4045825e00ee01d80eb296e03e4099403b899e003e00380fe801b0124006803b001e04940228133010e08bc086808f02f10116092803b297604e40848235021a052400a403b8022003c02280db011e00ea022c045024a062c1b8800f00ae04cc2548051009a510c6dc816d0f324d3c22c8db50f81015e0a4803b80760432026c18b129648d4026403b809200ea028c18b10ae48e4026cdb52a2e125c07f404586b603c424783710316003c0228133014e11ac06d4045800e03fc0c583e30742036c91e929b28ca039a01fc41d00d9003e01f804d021a01140078124808b0114086804d885a0042022c03f024a0124099822f0076004201fc429002100ee0ad800d024a12043ff808d223210ac04b800f026618f43068138801f52ec0078138806f0df4008403180da300412b8c0e805f1964024402d805a442a015c0b30f0602fa012c7a5029d008605c81050f660274135400d80221fd40ce400b966e006c580400380060ec2003c35706c2001c024800b00121d943fd91508017001c008849703220d84005814700ea049411781328017001c0c88361001a002c086400d800e0d84024835700121d943fd8f8d03de004424b819106be) (ReplayFast.packedGroup 6 0x86010804b16e6002430b87a3000256f434a9171004644bc3ae800f166d0086580804b16e61e8c8d38106803f01ac09f85d88037008c89440198012196c3358117022217aa00bc007002e006c00c8cde8037005c00c801f0036313200fc009006a09046ed401b89c600d200cc0090b5600d41b1835b000e1fcc0378018802f006c00b80e70fb200d200dc035000e002425a836318b2005c3058cd70c2e186403286dd00e9006630c8659092a51644cc861711ee1f840104017801218640048035000e005c6ed80eb0032133c5934019800e0d6c1b180350012376c07584f900361d9426e810f03de16ac00c82db05ba007c9688331084a0fd41388f1b056e32ec1ca952a803300d400480191bb5006e62c88df0145005e94d8009006a001c00b801b05ba14dc02340178012185c00b401b964e303c5d582290035005e003803506b61d9400b84dd06c61c6c0178033237e00c416e8b27084a3162019c07700ca31640308b1680631c6c3b291bf00662c042128c00805f00d41ad80530066007e19283270661005e94d80090cae16ac01a836306b6001c0c09459003e1d9430b871b00420674353801700920b7401780310f52017402988df02fe019486f405d8e364874872817f00ed00c6353871b0eca01e40d286a32439008638d876500da0084018805d00f2325c0d2829080631c6c03b875d00624632010ccd7164e303c62c8bab01f2008420e84b302ea08a409e81c88093335c60788d1197500be6b28b55185205d4017403586b6002401a87f31a2a001c652860b1a1a018c60e84b709f6039c94d804880c70d6c00485ab0c1634341b1803509ba001c3f98d150c2e1c6c26a8ddb2b7a033430c810f02da2cdc00a817b024201b2024cbbb0c1634343d18c1d1b72254442e858b0c322cda01ac073006a0d8c004835b000e01fc2dd84f90cae4a6c0c0801f01021cb48148593284e044c6318d0d183a2eec4cf806300da067421a804881030d6c004807f253613e403980351a1a30745dd95af288901fe1ad8007006a035c3e8874b00e6329468680e70f4613eca3280c7089e12dc4a085e1183a221491180a700fe49ba039c0350fa20d8c1ad8007001219a430884610e361d2c06b807318c500d6004835b006a374c68a403586c6002401a86170e35012659b8049183900d61b1800906b6001c2d58c631a2a02bc24a806f0cd21d9460e8d0d0f4600d459b948f0c3a1a9c6768065004647dc0bf95e721bd00d668687a3194a318c0ba80490972067426f845700da095c0418035232e0fa486640358b3e166c01a821a8093147c676822900922eea03eccc30dfe335a039c065243501860ba82dd005f00bc0d7405d85ba00ce3d184e8805f04b442d401f969a40a413192aa800b00141ad83590012001c073801f19be330c5d5847f005d007e00280e700120dc425f835b001e0d64003801f08fa00bc6268bf70456551c457803300fa2de2019d239045612a4412860b1b4900be1b8800f056601740178b9d02c62e3c575841f045e1c340198186805f00bc039405d89361f2c32b85bb06e210b402e812b00c2159c5a6858f0b221f6c0c0407385660dc458b8b010842515c115827716e61c34019c07324ed00be11a8033088a22bc91c9235005d01ce0b687990ea21b540e582ea805f08d41598371286a1cec01786ff008f182c623402fa88636e40b687990daa02c200fc00906b6003c6c38bdd186a07fc5b082291efe182c6bf400586e212fc1ad800f06b20024003855f0102007c6c38c7f17ba30d43e5849b000a051403a842d0256018404f9413169a065c30e81012902011a002c4b709361f2c1b88dcb109248e491a8217043236e4a22947f02da03ac3cc8d7f0ea2001200fc00706b2003c1ad80810956007c6268bf7045649b200fc49b0f9612ac23e855f06e20d6c0078359010a2e740b18b8f0182108445792351b7251fc3cc8751015a01d411783350e1a03ac0b6800580e6007c2388643000a1cb4395802e810b157c062819b03fe01d2040cc591986303c5d581e9095208ac328847f0b4a551c21080c3115e1c3435c811f01a901fe244948680fb10b47bc407980ca325a03bc0651801000e2d7800280e3149400140678a5e000a032c70f00050186216812280bb10b40a1405b8296055a017c02f053d0166122825880af2fc498c8da480a3001c1b2404da1920ebc4329565036101261dd86a7014e06cc00b817321d20eec35380a70366005c0b987a50822139a013c09b012a009a023c71b002900ce212842318fd0096036813d02ed008e284800280430214001400d846a003200ac5550326000a008c86d0ef610743d18058800700546b980bd004200441e784bd03de011c0118be50cd656f46ed806f02da470c0208d8f16d2365c68087a302f64ac4030894b129a19542478363247a225c94e8c89100e17c4132877b0b8235641b88429000602d2010c60b0022011c08183cf00fe0284a5d84bd0cda56fc0b68d59004a48444a68363112e099407a40118012182c019801100462f9401080332632011c09e8b6880670024019806f1b2d0046004803300462f948e1801100ca363c7a6930d06e210a42479260806700cc0048081009a01240118be506b61d947a685df212604f40364033809a00840118be500a215a420e813d1876002400a80330966))) (q (ReplayFast.packedGroup 5 0x19ac088923f09820eb435392f51f960074073800f0eca045c00c81f5000e00bc00180c5201241142d190348007335c4ae8cba8003007400c8009002e001c073802b008a01d400084c108a24b148ae810f001a08d401480c519ae000c00d400d998635fc0628023000640ca000c01d008a01d401580e70032002400b8007001a4bd40ea810f0a1e11641d686a700fa00040628655006608d401d8026801b007402280750056039c00c81f50012005c00381ad002a004c17d806d007e00940069011018a330a00ac0451d9606b401580170082003c028801d001219ac16982d10236143c10e80150a0a195401e843a8027011476581ad0056005c020800f00a20074004866b0caa1a2c016811b043a004c21d95690f261fda016c0090cd6043c1638095039e0894026402b803a00640fa80090cd6001c08592f5247e130430c80528053405c80c80711f35009e003801d0e96003c3b28017005200c481f401d8012182c004801d0017186400540218eca00a40119200803b007400485bb0d4e00841d68001001e013c3b280170e0200640d982351a9e00a46bf802708223ffc90a80670085007601080090b7600640078017000e52ec26093b500ba4574087810b01fa0c5430b800b22ba033428192ab002a1564164834922ea0b4c03486d7007e00b400e80468043003c00b80508033001c0108bab0032013c02d40198042001c5d5801900550086004866b03de013c01086570b76010402f80491482037ca5195e70bba175401a95b70ab215b202fc0170096058a02ec66b09821144111819900f500860278009001e005c02d8bbb17ba12d423e81632976184c2bf802108221324457926f1035016e0248009003210bc32d8017000e1fdc12e94c709424a4c9858113019e016c09481a1275600ea029cecb035a03a201ac0090b12290401a8224809f185c004404980124bd40ea810b0a61011e7ed91b900e246c2013c0090cd6005c08782d1058e4bd4112923f0982009c3058eca804f026c01381a121920b2c3538373238d00f634e85010ab900ee02785df002a54041994035821e177400a4033807607040da8f988063005c0038cc300be039a017c47f08fa2eaa005c0170016008603a800915d6528c5b085bb0cae1fdc084945916e5002e0058007164d002e5b0800b04562c040078b37001219ac23f81e709560b74968875d099e252c4a7895301d620244468819247e0cbc49d84c1077a2d52005c00b00422d840078b37000e03ea005c04b0012185c5b9802300161e8c89a93010001002e5b9802116c22c0425480750e3a513c005803d0fee01b44a983c70a76206458b80c1164d) (q (ReplayFast.packedGroup 4 0x1d440d2927b06b2001405585a30bfe110c8d740158006001c0258cd6801b012c001800719ae003c00580010096000c006822f188d0036007800d1bf201b400784ab002a07a400784451162224445792352472001c6fc80190356002c0c38335288651fc125816f02e21bac00d839d0e3e1ccc00e882306da171c077878300b2176409f82f4803b114c16f82f3071e007c1c6401b8096000c6d240199bf2003c0258003001606cc0008017000e4a4c98580bb019e0034127805519ae311c036847d045e061c19a80190e1a49dc3cd87a1192e05bc1ac8d0d02d603b43aa805880330a6412b84432a35005602580030002311a009c037045e08d45c540118016108c007c003002e012c6bf400d8846002a001c00d0016000400b8007001e108c001400f986a00e47bf400d801600340ba800f03121074241801325264c2c05d8135096e4e5c0218011129625343968883108a4a7417f81cd1c7e5622009c00f0312002c006816702ea005c0bd8d86801f00346fc800b002e001c00787c51955003e006800b002e001c20e8cc308f618f2006cdf900160004003800d084656441079456801b000400b8c348017002c0044003805e515a000c0090c16002430b80090cd6003c00b800102224bd491f8fcb09820eb43538003004235fa001c0010012) (ReplayFast.packedGroup 2 0x3800f001a00bc000800b0006012c00b80130956004426388af116248e44258bf1188e079ca21816f000a369402b865302760352002c7d100120044000800b0006012c00b800d0026003c255801517e2371c07385bb000e00bc26388af2472311ca21816d283a03ac9888d65246a06cc13b947f0f32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38717 : (runProg 6 (evenMask 217) (s38717,get4 s38717 0) p38717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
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
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h39 h56 h60 h63 h64 h72 h80 h88 h103 h106 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R Z6880 u64 64),(R u1 Z3 1)⟩,⟨Z694,Z4275,Z7792,Z694⟩,⟨Z1415,(R (R Z5204 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u108 Z2223 108),Z6072,(R u108 Z2223 108),(R u108 Z2223 108)⟩⟩,⟨⟨Z141,Z3527,(R Z7166 u64 64),Z141⟩,⟨Z967,Z4531,Z967,Z967⟩,⟨(R u29 Z1504 29),Z5371,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2469,Z6278,Z2469,Z2469⟩⟩,⟨⟨(R u72 Z331 72),Z3759,(R Z7417 u80 80),(R u72 Z331 72)⟩,⟨(R Z1119 u24 24),(R (R Z4933 u56 56) u120 120),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u106 Z1755 106),(R (R Z5547 u56 56) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2613 113),(R Z6446 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z533,Z4099,Z7540,Z533⟩,⟨Z1315,Z5060,Z1315,Z1315⟩,⟨Z1961,Z5741,Z1961,Z1961⟩,⟨Z2953,Z6684,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R Z6944 u80 80),(R u65 Z30 65)⟩,⟨(R Z772 u80 80),Z4334,Z7844,(R Z772 u80 80)⟩,⟨(R u60 Z1431 60),Z5238,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2298 45),Z6132,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u72 Z185 72),Z3589,Z7216,(R u72 Z185 72)⟩,⟨Z997,Z4583,Z997,Z997⟩,⟨(R u93 Z1536 93),Z5419,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),(R Z6320 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3813,(R Z7448 u80 80),(R u1 Z414 1)⟩,⟨Z1148,Z4956,Z1148,Z1148⟩,⟨Z1822,Z5596,Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z6532 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z4134,Z7607,Z556⟩,⟨Z1345,Z5090,Z1345,Z1345⟩,⟨(R u39 Z1993 39),(R (R Z5812 u56 56) u120 120),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z6747 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,Z7029,(R u65 Z63 65)⟩,⟨(R Z802 u8 8),Z4404,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1464 u124 124),Z5280,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2325 109),(R Z6176 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z264,Z3635,(R (R Z7306 u64 64) u80 80),Z264⟩,⟨Z1024,(R (R Z4680 u56 56) u120 120),Z1024,Z1024⟩,⟨(R u93 Z1591 93),Z5459,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z6358,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z476,Z3877,(R Z7475 u80 80),Z476⟩,⟨(R u88 Z1181 88),Z4982,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1854,Z5641,Z1854,Z1854⟩,⟨Z2777,Z6580,Z2777,Z2777⟩⟩,⟨⟨Z576,Z4172,(R Z7722 u64 64),Z576⟩,⟨Z1368,Z5117,Z1368,Z1368⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u60 Z3061 60),(R Z6790 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3470,Z7084,(R u1 Z100 1)⟩,⟨Z907,Z4463,Z907,Z907⟩,⟨(R u93 Z1488 93),Z5334,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6228,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3690,Z7390,(R u72 Z289 72)⟩,⟨(R u29 Z1051 29),Z4910,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1659,Z5511,Z1659,Z1659⟩,⟨(R u113 Z2558 113),(R Z6400 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4055,(R Z7500 u64 64),(R u106 Z501 106)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5008 u56 56) u120 120),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1928,Z5678,Z1928,Z1928⟩,⟨(R (R Z2835 u120 120) u127 127),Z6624,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4216,Z7755,(R u108 Z611 108)⟩,⟨Z1392,Z5151,Z1392,Z1392⟩,⟨(R u106 Z2180 106),Z6020,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3206,Z6840,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3323,Z6899,(R u1 Z18 1)⟩,⟨(R Z719 u80 80),Z4294,Z7804,(R Z719 u80 80)⟩,⟨Z1419,Z5211,Z1419,Z1419⟩,⟨Z2241,Z6086,Z2241,Z2241⟩⟩,⟨⟨(R Z163 u8 8),Z3536,(R Z7187 u64 64),(R Z163 u8 8)⟩,⟨Z979,(R (R Z4538 u56 56) u120 120),Z979,Z979⟩,⟨(R u29 Z1508 29),(R (R Z5378 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2478 108),(R Z6294 u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u72 Z380 72),Z3763,(R Z7434 u80 80),(R u72 Z380 72)⟩,⟨(R u88 Z1124 88),Z4939,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u39 Z1770 39),(R (R Z5555 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2617 113),Z6498,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z539,Z4104,Z7544,Z539⟩,⟨Z1323,Z5064,Z1323,Z1323⟩,⟨Z1967,(R (R Z5757 u56 56) u120 120),Z1967,Z1967⟩,⟨(R Z2971 u42 42),Z6693,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨Z35,Z3372,Z6953,Z35⟩,⟨Z778,Z4350,(R Z7850 u64 64),Z778⟩,⟨Z1440,(R (R Z5254 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6140,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,Z7261,(R u1 Z195 1)⟩,⟨Z1004,Z4602,Z1004,Z1004⟩,⟨(R u29 Z1556 29),Z5431,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z6332 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R Z7453 u80 80),(R u65 Z434 65)⟩,⟨Z1165,Z4964,Z1165,Z1165⟩,⟨Z1830,(R (R Z5604 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2726 113),Z6540,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z560,Z4140,(R Z7626 u64 64),Z560⟩,⟨Z1349,Z5097,Z1349,Z1349⟩,⟨(R (R u39 Z2001 39) u47 47),Z5954,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z3009 60),Z6768,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,Z7039,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4415,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1470 29),Z5301,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6194,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3642,Z7312,(R Z269 u8 8)⟩,⟨(R u88 Z1028 88),(R (R Z4694 u56 56) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5467,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z6366,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z485 u42 42),Z3881,(R Z7481 u80 80),(R Z485 u42 42)⟩,⟨Z1186,Z4989,Z1186,Z1186⟩,⟨(R u108 Z1859 108),Z5654,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2783 u120 120),Z6588,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z586,Z4182,(R Z7729 u64 64),Z586⟩,⟨Z1375,Z5125,Z1375,Z1375⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5992,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6795,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,Z7089,(R u1 Z104 1)⟩,⟨Z931,Z4479,Z931,Z931⟩,⟨(R u93 Z1492 93),Z5341,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6238,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z298,Z3706,(R Z7397 u64 64),Z298⟩,⟨(R u93 Z1082 93),Z4916,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5523,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z505 106),Z4065,Z7518,(R u106 Z505 106)⟩,⟨(R u29 Z1255 29),(R (R Z5017 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1940,(R (R Z5698 u56 56) u120 120),Z1940,Z1940⟩,⟨(R (R Z2839 u103 103) u127 127),Z6658,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4234,(R Z7765 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1396,Z5159,Z1396,Z1396⟩,⟨Z2205,(R Z6028 u64 64),Z2205,Z2205⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z6848,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,Z6906,(R u65 Z22 65)⟩,⟨Z724,Z4314,Z7810,Z724⟩,⟨(R u60 Z1423 60),Z5220,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2273 108),Z6102,(R u108 Z2273 108),(R u108 Z2273 108)⟩⟩,⟨⟨(R Z167 u8 8),Z3564,(R Z7196 u80 80),(R Z167 u8 8)⟩,⟨Z984,Z4548,Z984,Z984⟩,⟨(R u93 Z1528 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),(R Z6305 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3773,(R Z7439 u80 80),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1133 88),Z4943,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1812 u103 103),(R (R Z5577 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2651 u56 56),Z6510,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z544,Z4114,(R Z7556 u64 64),Z544⟩,⟨Z1330,Z5071,Z1330,Z1330⟩,⟨Z1973,Z5777,Z1973,Z1973⟩,⟨Z2990,(R Z6706 u64 64),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3378,(R Z7000 u64 64),(R u1 Z39 1)⟩,⟨Z784,(R (R Z4356 u56 56) u120 120),Z784,Z784⟩,⟨Z1445,Z5262,Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6152,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3615,(R Z7286 u64 64),(R u65 Z226 65)⟩,⟨(R Z1011 u24 24),(R (R Z4607 u56 56) u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5438,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2517 113),(R Z6338 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R Z7458 u80 80),(R u65 Z447 65)⟩,⟨(R Z1171 u24 24),Z4969,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1845,Z5612,Z1845,Z1845⟩,⟨Z2751,Z6552,Z2751,Z2751⟩⟩,⟨⟨Z564,Z4148,Z7701,Z564⟩,⟨Z1355,Z5103,Z1355,Z1355⟩,⟨(R u39 Z2032 39),Z5962,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6779 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R Z7071 u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4435,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1475 29),Z5316,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),Z6202,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3649,Z7347,(R u72 Z276 72)⟩,⟨(R u88 Z1032 88),(R (R Z4714 u56 56) u120 120),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5476,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2550 113),Z6378,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z491,Z3885,(R (R Z7485 u64 64) u80 80),Z491⟩,⟨Z1200,Z4996,Z1200,Z1200⟩,⟨Z1863,Z5661,Z1863,Z1863⟩,⟨Z2787,(R Z6598 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z594,Z4195,Z7735,Z594⟩,⟨Z1382,(R (R Z5134 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6000,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3158,Z6807,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R Z7094 u64 64),(R u65 Z118 65)⟩,⟨Z936,Z4496,Z936,Z936⟩,⟨(R u93 Z1496 93),Z5352,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2450,Z6254,Z2450,Z2450⟩⟩,⟨⟨(R u39 Z316 39),Z3722,(R Z7403 u80 80),(R u39 Z316 39)⟩,⟨Z1101,Z4922,Z1101,Z1101⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5532,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6420,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z517,Z4078,Z7523,Z517⟩,⟨(R u93 Z1281 93),Z5027,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1947,Z5712,Z1947,Z1947⟩,⟨(R u49 Z2908 49),(R Z6670 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4239 u56 56) u120 120),Z7772,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,(R (R Z5179 u56 56) u120 120),Z1407,Z1407⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6042 u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6857,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R Z6938 u80 80),(R u65 Z26 65)⟩,⟨(R Z748 u47 47),Z4320,Z7835,(R Z748 u47 47)⟩,⟨Z1427,Z5229,Z1427,Z1427⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6114,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩⟩,⟨⟨(R u72 Z178 72),Z3577,Z7204,(R u72 Z178 72)⟩,⟨Z989,Z4565,Z989,Z989⟩,⟨(R u93 Z1532 93),(R (R Z5408 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R Z6312 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3795,(R (R Z7443 u64 64) u80 80),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u88 Z1137 88),Z4952,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1817 u103 103),Z5589,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2678 u124 124),Z6518,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z550,Z4124,(R Z7563 u64 64),Z550⟩,⟨Z1337,Z5082,Z1337,Z1337⟩,⟨(R u39 Z1981 39),(R (R Z5803 u56 56) u120 120),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2999,Z6715,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,Z7012,(R u1 Z43 1)⟩,⟨Z793,Z4379,Z793,Z793⟩,⟨Z1460,Z5271,Z1460,Z1460⟩,⟨(R u109 Z2321 109),Z6164,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z244,Z3619,(R Z7299 u80 80),Z244⟩,⟨(R u88 Z1020 88),Z4676,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u93 Z1580 93),Z5448,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R (R Z6346 u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z465,Z3873,(R Z7463 u80 80),Z465⟩,⟨(R u88 Z1177 88),Z4977,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u108 Z1849 108),Z5620,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2757 u56 56),(R Z6566 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z568,Z4167,Z7708,Z568⟩,⟨Z1359,Z5109,Z1359,Z1359⟩,⟨(R u72 Z2069 72),(R Z5970 u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6784 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3463,(R Z7078 u80 80),(R u1 Z90 1)⟩,⟨Z900,Z4448,Z900,Z900⟩,⟨(R u93 Z1484 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z6214,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3675,Z7366,(R u72 Z285 72)⟩,⟨Z1039,Z4906,Z1039,Z1039⟩,⟨Z1645,Z5497,Z1645,Z1645⟩,⟨(R u113 Z2554 113),Z6388,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z497,Z4050,Z7490,Z497⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5002,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u109 Z1905 109),(R (R Z5668 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6610,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4204,Z7742,(R u108 Z601 108)⟩,⟨Z1388,Z5142,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6012,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3183 u61 61),Z6833,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,Z7147,(R u65 Z128 65)⟩,⟨Z957,Z4508,Z957,Z957⟩,⟨Z1500,Z5358,Z1500,Z1500⟩,⟨(R (R Z2459 u47 47) u64 64),Z6264,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩⟩,⟨⟨(R u39 Z320 39),Z3737,(R (R Z7410 u64 64) u80 80),(R u39 Z320 39)⟩,⟨Z1114,Z4927,Z1114,Z1114⟩,⟨Z1735,(R (R Z5538 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z522,Z4084,Z7534,Z522⟩,⟨(R u93 Z1293 93),(R (R Z5052 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1951,Z5720,Z1951,Z1951⟩,⟨Z2942,Z6678,Z2942,Z2942⟩⟩,⟨⟨Z685,Z4248,(R Z7786 u64 64),Z685⟩,⟨Z1411,Z5197,Z1411,Z1411⟩,⟨(R u108 Z2219 108),Z6062,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6874,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,Z6887,(R u1 Z5 1)⟩,⟨Z695,Z4276,(R Z7793 u64 64),Z695⟩,⟨Z1416,Z5206,Z1416,Z1416⟩,⟨(R u108 Z2224 108),Z6080,(R u108 Z2224 108),(R u108 Z2224 108)⟩⟩,⟨⟨Z155,Z3528,Z7168,Z155⟩,⟨Z968,Z4534,Z968,Z968⟩,⟨(R u29 Z1505 29),Z5373,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2472 108),Z6284,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u72 Z332 72),Z3760,(R Z7419 u80 80),(R u72 Z332 72)⟩,⟨Z1120,Z4935,Z1120,Z1120⟩,⟨(R u106 Z1756 106),Z5549,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2614 113),(R Z6448 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z534,Z4100,Z7541,Z534⟩,⟨Z1316,Z5061,Z1316,Z1316⟩,⟨Z1962,(R (R Z5743 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u60 Z2959 60),(R Z6685 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,(R (R Z6945 u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R Z773 u80 80),Z4335,(R Z7845 u64 64),(R Z773 u80 80)⟩,⟨(R u60 Z1432 60),(R (R Z5243 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2299 45),Z6134,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u72 Z186 72),Z3591,Z7242,(R u72 Z186 72)⟩,⟨Z998,Z4584,Z998,Z998⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z6326 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,(R Z7449 u80 80),(R u1 Z415 1)⟩,⟨Z1160,Z4957,Z1160,Z1160⟩,⟨Z1824,Z5599,Z1824,Z1824⟩,⟨(R u113 Z2713 113),Z6534,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z557,Z4135,(R Z7622 u64 64),Z557⟩,⟨Z1346,Z5091,Z1346,Z1346⟩,⟨(R u39 Z1996 39),(R (R Z5853 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6753,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R Z7030 u64 64),(R u65 Z64 65)⟩,⟨Z830,(R (R Z4405 u56 56) u120 120),Z830,Z830⟩,⟨(R Z1465 u124 124),(R (R Z5281 u56 56) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2326 109),Z6180,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z265,Z3637,Z7309,Z265⟩,⟨Z1025,Z4686,Z1025,Z1025⟩,⟨(R u93 Z1593 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z6360,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3878,(R Z7477 u80 80),(R Z481 u42 42)⟩,⟨(R u88 Z1182 88),Z4985,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u108 Z1855 108),(R (R Z5643 u56 56) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2780,Z6582,Z2780,Z2780⟩⟩,⟨⟨Z577,(R (R Z4174 u56 56) u120 120),Z7725,Z577⟩,⟨Z1369,Z5118,Z1369,Z1369⟩,⟨(R Z2107 u42 42),Z5986,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3067 60),(R Z6791 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3471,Z7085,(R u1 Z101 1)⟩,⟨Z908,Z4464,Z908,Z908⟩,⟨(R u93 Z1489 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z6232 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z290,Z3691,(R Z7391 u64 64),Z290⟩,⟨(R u93 Z1070 93),Z4911,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5512,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6406,Z2575,Z2575⟩⟩,⟨⟨Z502,Z4056,Z7513,Z502⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5010,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1936,Z5693,Z1936,Z1936⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6628 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4219,(R Z7758 u64 64),(R Z612 u80 80)⟩,⟨Z1393,Z5152,Z1393,Z1393⟩,⟨(R u106 Z2182 106),Z6022,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3207,Z6842,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R Z6900 u64 64),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),(R (R Z4298 u56 56) u120 120),(R Z7807 u64 64),(R Z720 u80 80)⟩,⟨(R u60 Z1420 60),Z5213,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6088,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩⟩,⟨⟨(R Z164 u8 8),Z3538,(R Z7191 u80 80),(R Z164 u8 8)⟩,⟨Z980,(R (R Z4539 u56 56) u120 120),Z980,Z980⟩,⟨(R u29 Z1509 29),Z5380,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2485 u80 80),(R Z6296 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3764,(R Z7435 u80 80),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1125 88),Z4940,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u39 Z1783 39),Z5557,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2626,Z6500,Z2626,Z2626⟩⟩,⟨⟨Z541,(R (R Z4106 u56 56) u120 120),(R Z7545 u64 64),Z541⟩,⟨Z1327,Z5067,Z1327,Z1327⟩,⟨Z1969,Z5759,Z1969,Z1969⟩,⟨(R u106 Z2978 106),Z6696,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,Z6963,(R u1 Z36 1)⟩,⟨Z780,Z4351,(R Z7851 u64 64),Z780⟩,⟨Z1441,Z5256,Z1441,Z1441⟩,⟨(R u109 Z2314 109),Z6146,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3596,Z7268,(R u1 Z200 1)⟩,⟨Z1005,Z4603,Z1005,Z1005⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5432,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2514 113),(R Z6333 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R Z7455 u80 80),(R u65 Z440 65)⟩,⟨Z1167,Z4966,Z1167,Z1167⟩,⟨Z1831,Z5606,Z1831,Z1831⟩,⟨Z2731,Z6546,Z2731,Z2731⟩⟩,⟨⟨Z561,Z4142,Z7628,Z561⟩,⟨Z1351,(R (R Z5098 u56 56) u120 120),Z1351,Z1351⟩,⟨(R (R u39 Z2002 39) u47 47),Z5956,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u63 Z3011 63),Z6770,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,Z7054,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4416,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1471 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z6196,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3644,Z7314,(R Z270 u8 8)⟩,⟨Z1029,(R (R Z4695 u56 56) u120 120),Z1029,Z1029⟩,⟨(R Z1629 u64 64),(R (R Z5469 u56 56) u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2531 49),Z6368,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z486,Z3882,(R (R Z7482 u64 64) u80 80),Z486⟩,⟨Z1187,Z4991,Z1187,Z1187⟩,⟨Z1860,Z5657,Z1860,Z1860⟩,⟨(R Z2784 u120 120),Z6592,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z588 u44 44),Z4184,(R Z7731 u64 64),(R Z588 u44 44)⟩,⟨Z1376,Z5127,Z1376,Z1376⟩,⟨(R u109 Z2121 109),Z5994,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6798,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,Z7091,(R u65 Z115 65)⟩,⟨Z932,Z4490,Z932,Z932⟩,⟨(R u93 Z1493 93),Z5342,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z6242,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z300,Z3716,(R Z7398 u80 80),Z300⟩,⟨(R u93 Z1083 93),(R (R Z4917 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6414,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z506,Z4074,Z7520,Z506⟩,⟨(R u29 Z1260 29),Z5019,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1943,(R (R Z5703 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2895 49),Z6660,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4235,(R Z7768 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1400,Z5160,Z1400,Z1400⟩,⟨Z2209,Z6030,Z2209,Z2209⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6850,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R Z6935 u80 80),(R u65 Z23 65)⟩,⟨Z729,Z4315,(R Z7811 u64 64),Z729⟩,⟨Z1424,Z5223,Z1424,Z1424⟩,⟨(R u108 Z2275 108),Z6106,(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨(R u72 Z172 72),Z3566,(R Z7198 u80 80),(R u72 Z172 72)⟩,⟨Z985,Z4553,Z985,Z985⟩,⟨(R u93 Z1529 93),Z5388,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),(R Z6306 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3774,(R Z7440 u80 80),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u88 Z1134 88),Z4946,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1813 u103 103),Z5579,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6512,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z545,Z4115,Z7559,Z545⟩,⟨Z1333,Z5073,Z1333,Z1333⟩,⟨Z1974,(R (R Z5779 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u106 Z2991 106),(R Z6708 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3380,Z7001,(R u1 Z40 1)⟩,⟨Z787,Z4363,Z787,Z787⟩,⟨Z1447,Z5263,Z1447,Z1447⟩,⟨(R u109 Z2318 109),Z6154,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3616,(R Z7291 u64 64),(R u65 Z227 65)⟩,⟨(R u88 Z1016 88),(R (R Z4608 u56 56) u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u29 Z1567 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R Z6340 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3861,(R Z7459 u80 80),Z455⟩,⟨(R Z1172 u24 24),Z4970,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1846 108),(R (R Z5613 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2752,Z6556,Z2752,Z2752⟩⟩,⟨⟨Z565,Z4152,Z7703,Z565⟩,⟨Z1356,Z5104,Z1356,Z1356⟩,⟨(R u39 Z2035 39),Z5964,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6780 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3458,(R Z7073 u80 80),Z87⟩,⟨(R u113 (R u65 Z876 65) 113),Z4436,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1477 29),Z5317,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2339 45),Z6204,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3651,Z7351,(R u72 Z277 72)⟩,⟨(R u88 Z1033 88),(R (R Z4716 u56 56) u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u88 Z1637 88),(R (R Z5477 u56 56) u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2551 113),Z6380,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3886,(R Z7486 u80 80),(R u106 Z492 106)⟩,⟨(R u88 Z1228 88),Z4997,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z1864 108),Z5663,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z6600 u64 64),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4198,Z7737,(R u108 Z595 108)⟩,⟨Z1383,Z5136,Z1383,Z1383⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6006,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6809,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,Z7126,(R u65 Z125 65)⟩,⟨Z941,(R (R Z4498 u56 56) u120 120),Z941,Z941⟩,⟨(R u93 Z1497 93),Z5353,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6256,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z317,Z3724,(R Z7405 u80 80),Z317⟩,⟨Z1102,Z4923,Z1102,Z1102⟩,⟨Z1712,Z5533,Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6426,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z518,Z4079,(R Z7530 u64 64),Z518⟩,⟨(R u93 Z1286 93),(R (R Z5043 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,(R (R Z5713 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2921 113),(R Z6672 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4240 u56 56) u120 120),(R Z7775 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,Z5181,Z1408,Z1408⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6044 u80 80),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3306,Z6859,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R Z6940 u80 80),(R u65 Z27 65)⟩,⟨(R Z750 u47 47),Z4326,(R Z7836 u64 64),(R Z750 u47 47)⟩,⟨(R u60 Z1428 60),Z5230,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6126,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩⟩,⟨⟨(R u72 Z179 72),Z3578,Z7206,(R u72 Z179 72)⟩,⟨Z991,Z4568,Z991,Z991⟩,⟨(R u93 Z1533 93),Z5410,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R Z6314 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3799,(R Z7444 u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1138,Z4953,Z1138,Z1138⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨(R (R Z2679 u120 120) u124 124),Z6520,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z551,Z4126,Z7582,Z551⟩,⟨Z1342,Z5083,Z1342,Z1342⟩,⟨(R u39 Z1983 39),Z5805,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6716 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,(R Z7015 u64 64),(R u1 Z44 1)⟩,⟨Z796,Z4387,Z796,Z796⟩,⟨(R Z1461 u124 124),(R (R Z5273 u56 56) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2322 109),(R Z6168 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3620,(R Z7301 u80 80),Z247⟩,⟨(R u88 Z1021 88),(R (R Z4677 u56 56) u120 120),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u93 Z1581 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R (R Z6348 u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z470,Z3874,(R Z7464 u80 80),Z470⟩,⟨(R u88 Z1178 88),Z4979,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1850,(R (R Z5621 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2768,(R Z6568 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z570,Z4168,Z7710,Z570⟩,⟨Z1360,(R (R Z5111 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u72 Z2071 72),(R Z5972 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z3051 u127 127),(R Z6785 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3464,(R Z7080 u80 80),(R u1 Z91 1)⟩,⟨Z901,Z4452,Z901,Z901⟩,⟨(R u93 Z1485 93),Z5325,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z6216,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3677,Z7373,(R u72 Z286 72)⟩,⟨Z1042,Z4907,Z1042,Z1042⟩,⟨(R u88 Z1647 88),(R (R Z5499 u56 56) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2555 113),Z6392,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4051,Z7492,(R u106 Z498 106)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5003,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u109 Z1906 109),Z5670,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2805 63),Z6612,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z605,Z4210,Z7743,Z605⟩,⟨Z1389,Z5143,Z1389,Z1389⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6014,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3195,Z6835,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R Z7162 u64 64),(R u65 Z129 65)⟩,⟨Z959,Z4519,Z959,Z959⟩,⟨(R u29 Z1501 29),(R (R Z5359 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6270,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z321 u8 8),Z3739,(R Z7412 u80 80),(R Z321 u8 8)⟩,⟨(R Z1116 u24 24),Z4928,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1736 u42 42),Z5540,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2604 113),Z6436,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z524,Z4087,Z7535,Z524⟩,⟨Z1304,Z5057,Z1304,Z1304⟩,⟨Z1956,(R (R Z5721 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2946,Z6680,Z2946,Z2946⟩⟩,⟨⟨Z686,Z4254,Z7787,Z686⟩,⟨Z1412,Z5198,Z1412,Z1412⟩,⟨(R u108 Z2220 108),Z6064,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6876,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z6893,(R u1 Z12 1)⟩,⟨Z696,Z4280,(R Z7796 u64 64),Z696⟩,⟨(R u60 Z1417 60),Z5209,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2225 108),Z6082,(R u108 Z2225 108),(R u108 Z2225 108)⟩⟩,⟨⟨Z161,Z3531,(R Z7172 u64 64),Z161⟩,⟨Z970,Z4536,Z970,Z970⟩,⟨(R u29 Z1506 29),Z5376,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2473 108),Z6288,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u72 Z334 72),Z3761,(R Z7421 u80 80),(R u72 Z334 72)⟩,⟨(R Z1121 u24 24),Z4937,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1761,Z5553,Z1761,Z1761⟩,⟨(R u113 Z2615 113),Z6494,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z536,Z4102,Z7542,Z536⟩,⟨Z1321,Z5062,Z1321,Z1321⟩,⟨Z1963,Z5745,Z1963,Z1963⟩,⟨(R u60 Z2961 60),(R Z6688 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z6950,(R u65 Z32 65)⟩,⟨(R Z774 u80 80),Z4336,Z7846,(R Z774 u80 80)⟩,⟨(R u60 Z1433 60),Z5248,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2301 45),Z6136,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z191,Z3593,(R Z7247 u64 64),Z191⟩,⟨Z999,Z4599,Z999,Z999⟩,⟨(R u29 Z1554 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R Z6328 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3823,(R Z7451 u80 80),(R u1 Z420 1)⟩,⟨Z1161,Z4960,Z1161,Z1161⟩,⟨Z1825,Z5602,Z1825,Z1825⟩,⟨(R u113 Z2714 113),Z6536,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z558,Z4136,Z7623,Z558⟩,⟨Z1347,Z5093,Z1347,Z1347⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z5858 u56 56) u120 120),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6763 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,Z7032,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4406 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z5283,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z6184,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z267,Z3639,Z7310,Z267⟩,⟨(R u88 Z1026 88),Z4687,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6362,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z482 u42 42),Z3879,(R (R Z7478 u64 64) u80 80),(R Z482 u42 42)⟩,⟨(R u88 Z1183 88),Z4986,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1856,Z5645,Z1856,Z1856⟩,⟨(R Z2781 u120 120),Z6584,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z579,(R (R Z4175 u56 56) u120 120),(R Z7726 u64 64),Z579⟩,⟨Z1370,Z5121,Z1370,Z1370⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5988,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z6792 u64 64) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3472,Z7086,(R u1 Z102 1)⟩,⟨Z929,Z4469,Z929,Z929⟩,⟨(R u93 Z1490 93),Z5338,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z6234 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z291,Z3703,Z7393,Z291⟩,⟨(R u93 Z1076 93),Z4912,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5517 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6408,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u106 Z503 106),Z4058,Z7514,(R u106 Z503 106)⟩,⟨(R (R u88 Z1249 88) u120 120),Z5015,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z1937,(R (R Z5694 u56 56) u120 120),Z1937,Z1937⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6654,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z618,Z4230,Z7761,Z618⟩,⟨Z1394,(R (R Z5153 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u106 Z2187 106),Z6024,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3208,Z6844,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,Z6901,(R u65 Z20 65)⟩,⟨(R Z721 u80 80),(R (R Z4300 u56 56) u120 120),Z7808,(R Z721 u80 80)⟩,⟨Z1421,Z5217,Z1421,Z1421⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6092,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩⟩,⟨⟨Z165,Z3540,(R Z7193 u80 80),Z165⟩,⟨Z982,(R (R Z4540 u56 56) u120 120),Z982,Z982⟩,⟨(R u29 Z1510 29),Z5384,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),(R Z6298 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3765,(R Z7436 u80 80),(R u72 Z383 72)⟩,⟨Z1131,Z4941,Z1131,Z1131⟩,⟨Z1789,(R (R Z5573 u56 56) u120 120),Z1789,Z1789⟩,⟨Z2628,Z6502,Z2628,Z2628⟩⟩,⟨⟨Z542,(R (R Z4107 u56 56) u120 120),Z7553,Z542⟩,⟨Z1328,Z5068,Z1328,Z1328⟩,⟨Z1971,Z5774,Z1971,Z1971⟩,⟨Z2979,(R Z6700 u64 64),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,Z6966,(R u1 Z37 1)⟩,⟨Z781,Z4352,Z781,Z781⟩,⟨Z1442,Z5258,Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z6148,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,Z7279,(R u1 Z201 1)⟩,⟨Z1009,Z4604,Z1009,Z1009⟩,⟨(R u29 Z1564 29),Z5434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z6334 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R Z7456 u80 80),(R u65 Z441 65)⟩,⟨(R Z1169 u24 24),Z4967,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1834,Z5608,Z1834,Z1834⟩,⟨Z2734,Z6548,Z2734,Z2734⟩⟩,⟨⟨Z562,Z4146,(R Z7629 u64 64),Z562⟩,⟨Z1353,Z5100,Z1353,Z1353⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨(R u63 Z3018 63),Z6775,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R Z7068 u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4427,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1473 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6198,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3645,Z7316,(R Z273 u8 8)⟩,⟨Z1030,(R (R Z4696 u56 56) u120 120),Z1030,Z1030⟩,⟨(R (R Z1630 u24 24) u64 64),Z5471,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2532 49),Z6370,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z3883,(R Z7483 u80 80),Z488⟩,⟨Z1191,Z4992,Z1191,Z1191⟩,⟨(R u108 Z1861 108),Z5658,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2785,Z6594,Z2785,Z2785⟩⟩,⟨⟨(R Z589 u44 44),Z4190,(R Z7732 u64 64),(R Z589 u44 44)⟩,⟨Z1380,Z5129,Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z5996,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6800,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,Z7092,(R u65 Z116 65)⟩,⟨Z933,Z4491,Z933,Z933⟩,⟨(R u93 Z1494 93),Z5347,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6244,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z314,Z3718,(R Z7400 u80 80),Z314⟩,⟨Z1091,Z4919,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5528 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z512,Z4075,(R Z7521 u64 64),Z512⟩,⟨(R u29 Z1261 29),Z5023,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1945,Z5708,Z1945,Z1945⟩,⟨(R u49 Z2902 49),Z6664,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4236,Z7770,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1403,(R (R Z5161 u56 56) u120 120),Z1403,Z1403⟩,⟨(R (R Z2210 u44 44) u47 47),Z6032,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z6852,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,(R Z6936 u80 80),(R u65 Z24 65)⟩,⟨Z745,Z4317,Z7813,Z745⟩,⟨Z1425,Z5224,Z1425,Z1425⟩,⟨(R u108 Z2277 108),(R Z6110 u80 80),(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨(R u72 Z173 72),Z3574,(R Z7200 u80 80),(R u72 Z173 72)⟩,⟨Z986,Z4555,Z986,Z986⟩,⟨(R u93 Z1530 93),Z5403,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2498 49),(R Z6308 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3793,(R Z7441 u80 80),(R u72 Z392 72)⟩,⟨(R u88 Z1135 88),Z4947,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1814 u103 103),(R (R Z5582 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6514,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z546,Z4122,(R Z7560 u64 64),Z546⟩,⟨Z1335,Z5077,Z1335,Z1335⟩,⟨Z1975,Z5781,Z1975,Z1975⟩,⟨(R u106 Z2992 106),(R Z6712 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,Z7007,(R u1 Z41 1)⟩,⟨Z789,Z4364,Z789,Z789⟩,⟨Z1451,(R (R Z5264 u56 56) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2319 109),Z6156,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3617,(R Z7296 u80 80),(R u65 Z232 65)⟩,⟨Z1017,Z4615,Z1017,Z1017⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5441,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2519 113),(R Z6342 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3866,(R (R Z7460 u64 64) u80 80),Z459⟩,⟨(R Z1173 u24 24),Z4973,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1847,Z5615,Z1847,Z1847⟩,⟨Z2754,Z6560,Z2754,Z2754⟩⟩,⟨⟨Z566,Z4156,(R Z7704 u64 64),Z566⟩,⟨Z1357,Z5105,Z1357,Z1357⟩,⟨Z2041,Z5966,Z2041,Z2041⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6782 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R Z7074 u80 80),Z88⟩,⟨Z883,Z4446,Z883,Z883⟩,⟨(R u29 Z1478 29),Z5321,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6210,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z281,Z3671,(R Z7352 u64 64),Z281⟩,⟨(R u88 Z1034 88),Z4904,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u88 Z1641 88),Z5479,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2552 113),Z6382,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3938,(R (R Z7487 u64 64) u80 80),(R u106 Z495 106)⟩,⟨(R u88 Z1229 88),(R (R Z4998 u56 56) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1867,Z5666,Z1867,Z1867⟩,⟨(R u63 Z2802 63),Z6606,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z599,Z4202,Z7739,Z599⟩,⟨Z1384,Z5138,Z1384,Z1384⟩,⟨(R u106 Z2171 106),Z6008,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6812,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R Z7127 u64 64),(R u65 Z126 65)⟩,⟨Z943,(R (R Z4499 u56 56) u120 120),Z943,Z943⟩,⟨(R u93 Z1498 93),Z5354,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u44 44) u47 47),Z6258,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩⟩,⟨⟨(R u39 Z318 39),Z3733,(R Z7407 u80 80),(R u39 Z318 39)⟩,⟨Z1112,Z4924,Z1112,Z1112⟩,⟨(R Z1733 u42 42),Z5536,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z519,Z4080,Z7531,Z519⟩,⟨(R u93 Z1287 93),Z5045,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1949,Z5715,Z1949,Z1949⟩,⟨(R u113 Z2928 113),Z6674,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,Z4246,Z7783,Z671⟩,⟨Z1409,(R (R Z5183 u56 56) u120 120),Z1409,Z1409⟩,⟨(R Z2215 u47 47),Z6046,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6870,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R Z6941 u80 80),(R u65 Z28 65)⟩,⟨Z767,Z4327,Z7838,Z767⟩,⟨(R u60 Z1429 60),(R (R Z5231 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2286 108),Z6128,(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨(R u72 Z180 72),Z3579,Z7207,(R u72 Z180 72)⟩,⟨Z992,Z4572,Z992,Z992⟩,⟨(R u93 Z1534 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R Z6316 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3800,(R Z7445 u80 80),Z406⟩,⟨Z1140,Z4954,Z1140,Z1140⟩,⟨Z1819,Z5593,Z1819,Z1819⟩,⟨(R (R Z2680 u120 120) u124 124),Z6524,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z554,Z4130,Z7584,Z554⟩,⟨Z1343,(R (R Z5084 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u39 Z1984 39),(R (R Z5807 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u60 Z3002 60),Z6725,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,Z7022,(R u1 Z45 1)⟩,⟨(R Z798 u8 8),Z4399,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1462 u124 124),Z5275,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2323 109),Z6170,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z255,Z3632,(R Z7303 u80 80),Z255⟩,⟨(R u88 Z1022 88),(R (R Z4678 u56 56) u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u93 Z1582 93),Z5454,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z6350,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z471,Z3875,(R Z7466 u80 80),Z471⟩,⟨(R u88 Z1179 88),Z4980,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u108 Z1852 108),Z5623,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2769,Z6572,Z2769,Z2769⟩⟩,⟨⟨Z571,Z4170,(R Z7711 u64 64),Z571⟩,⟨Z1362,Z5113,Z1362,Z1362⟩,⟨(R u72 Z2074 72),Z5974,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u60 Z3054 60),(R Z6787 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R (R Z7081 u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z904,(R (R Z4454 u56 56) u120 120),Z904,Z904⟩,⟨(R u93 Z1486 93),Z5329,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6220,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3680,Z7384,(R u72 Z287 72)⟩,⟨(R u29 Z1044 29),Z4908,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u88 Z1650 88),Z5501,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2556 113),Z6396,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z499,Z4052,Z7493,Z499⟩,⟨(R u88 Z1238 88),Z5006,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z1920 u103 103),Z5674,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6616,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4211,Z7744,(R u108 Z606 108)⟩,⟨Z1390,(R (R Z5144 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6016,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3196,(R Z6838 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,Z7163,(R u65 Z130 65)⟩,⟨Z960,Z4520,Z960,Z960⟩,⟨(R u29 Z1502 29),Z5368,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2466 108),Z6272,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u72 Z328 72),Z3756,(R Z7414 u80 80),(R u72 Z328 72)⟩,⟨(R Z1117 u24 24),Z4931,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u106 Z1749 106),Z5545,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2605 113),Z6440,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z528,Z4088,Z7536,Z528⟩,⟨Z1307,Z5058,Z1307,Z1307⟩,⟨Z1957,Z5723,Z1957,Z1957⟩,⟨(R u60 Z2947 60),Z6681,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z688,Z4270,Z7789,Z688⟩,⟨Z1413,Z5199,Z1413,Z1413⟩,⟨(R u108 Z2221 108),Z6068,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z6877 u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3320,Z6897,(R u1 Z15 1)⟩,⟨(R Z718 u80 80),Z4290,Z7803,(R Z718 u80 80)⟩,⟨Z1418,Z5210,Z1418,Z1418⟩,⟨Z2235,Z6084,Z2235,Z2235⟩⟩,⟨⟨(R Z162 u8 8),Z3533,Z7177,(R Z162 u8 8)⟩,⟨Z972,(R (R Z4537 u56 56) u120 120),Z972,Z972⟩,⟨(R u29 Z1507 29),Z5377,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2475,(R Z6292 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R Z352 u103 103),Z3762,(R (R Z7422 u64 64) u80 80),(R Z352 u103 103)⟩,⟨(R u88 Z1122 88),Z4938,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1765,Z5554,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6496,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z537,Z4103,Z7543,Z537⟩,⟨Z1322,Z5063,Z1322,Z1322⟩,⟨Z1966,(R (R Z5748 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2964,Z6692,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,Z6951,(R u65 Z34 65)⟩,⟨Z776,Z4347,(R Z7848 u64 64),Z776⟩,⟨Z1434,Z5249,Z1434,Z1434⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6138,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨Z194,Z3594,(R Z7256 u64 64),Z194⟩,⟨Z1003,Z4600,Z1003,Z1003⟩,⟨(R u29 Z1555 29),Z5429,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6330 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3830,(R (R Z7452 u64 64) u80 80),(R u1 Z421 1)⟩,⟨Z1164,(R (R Z4962 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R u113 Z2720 113),Z6538,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z559,Z4138,Z7625,Z559⟩,⟨Z1348,Z5096,Z1348,Z1348⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z5864 u56 56) u120 120),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u60 Z3007 60),Z6766,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,(R Z7033 u64 64),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4408 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,Z6192,Z2329,Z2329⟩⟩,⟨⟨(R Z268 u8 8),Z3641,Z7311,(R Z268 u8 8)⟩,⟨(R u88 Z1027 88),(R (R Z4693 u56 56) u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z1627 u24 24),Z5464,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2529 49),Z6365,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3880,(R Z7479 u80 80),(R Z483 u42 42)⟩,⟨(R u88 Z1184 88),(R (R Z4987 u56 56) u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u108 Z1858 108),(R (R Z5648 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2782 u120 120),Z6586,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z582,(R (R Z4176 u56 56) u120 120),Z7728,Z582⟩,⟨Z1374,(R (R Z5123 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5990,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6793,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,Z7087,(R u1 Z103 1)⟩,⟨Z930,Z4471,Z930,Z930⟩,⟨(R u93 Z1491 93),Z5340,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R Z6236 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z293,Z3704,(R Z7394 u64 64),Z293⟩,⟨(R u93 Z1077 93),Z4915,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5521,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6410,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u106 Z504 106),Z4063,Z7516,(R u106 Z504 106)⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨Z1939,Z5696,Z1939,Z1939⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6656,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4232,(R Z7762 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1395,Z5155,Z1395,Z1395⟩,⟨Z2189,(R Z6026 u64 64),Z2189,Z2189⟩,⟨Z3209,(R Z6847 u64 64),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R Z6902 u80 80),(R u65 Z21 65)⟩,⟨Z722,Z4307,Z7809,Z722⟩,⟨(R u60 Z1422 60),(R (R Z5218 u56 56) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6100 u64 64),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩⟩,⟨⟨(R Z166 u8 8),Z3542,(R Z7194 u80 80),(R Z166 u8 8)⟩,⟨Z983,Z4547,Z983,Z983⟩,⟨(R u93 Z1527 93),Z5385,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2493 49),(R Z6300 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3767,(R Z7438 u80 80),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u88 Z1132 88),Z4942,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1811,Z5575,Z1811,Z1811⟩,⟨(R u60 Z2648 60),Z6504,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z543,(R (R Z4108 u56 56) u120 120),Z7555,Z543⟩,⟨Z1329,(R (R Z5069 u56 56) u120 120),Z1329,Z1329⟩,⟨Z1972,(R (R Z5775 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u106 Z2989 106),Z6704,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,Z6984,(R u1 Z38 1)⟩,⟨Z783,(R (R Z4354 u56 56) u120 120),Z783,Z783⟩,⟨Z1444,Z5259,Z1444,Z1444⟩,⟨(R u109 Z2316 109),Z6150,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,Z7285,(R u65 Z221 65)⟩,⟨(R Z1010 u24 24),(R (R Z4606 u56 56) u120 120),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u29 Z1565 29),Z5437,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),(R Z6336 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3859,(R Z7457 u80 80),(R u65 Z446 65)⟩,⟨(R Z1170 u24 24),Z4968,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1837,Z5611,Z1837,Z1837⟩,⟨Z2743,Z6550,Z2743,Z2743⟩⟩,⟨⟨Z563,Z4147,Z7697,Z563⟩,⟨Z1354,Z5102,Z1354,Z1354⟩,⟨(R u39 Z2031 39),Z5960,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3045,(R Z6778 u64 64),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,(R Z7069 u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4432,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1474 29),Z5315,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z6200,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u72 Z275 72),Z3647,Z7323,(R u72 Z275 72)⟩,⟨Z1031,Z4703,Z1031,Z1031⟩,⟨(R (R Z1631 u24 24) u64 64),Z5475,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2549 113),Z6372,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3884,(R Z7484 u80 80),(R u106 Z489 106)⟩,⟨Z1193,Z4993,Z1193,Z1193⟩,⟨(R u108 Z1862 108),(R (R Z5659 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2786 u120 120),Z6596,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z593,Z4191,Z7733,Z593⟩,⟨Z1381,Z5132,Z1381,Z1381⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5998,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z7093,(R u65 Z117 65)⟩,⟨Z934,Z4492,Z934,Z934⟩,⟨(R u93 Z1495 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6252,Z2435,Z2435⟩⟩,⟨⟨(R u39 Z315 39),Z3719,(R Z7402 u80 80),(R u39 Z315 39)⟩,⟨Z1095,Z4921,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5530,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z6418,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z513,Z4076,Z7522,Z513⟩,⟨(R u29 Z1273 29),(R (R Z5025 u56 56) u120 120),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1946,Z5711,Z1946,Z1946⟩,⟨(R u49 Z2907 49),Z6668,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4238 u56 56) u120 120),Z7771,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,Z5163,Z1406,Z1406⟩,⟨(R (R Z2211 u44 44) u47 47),Z6036,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z6855 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R Z6937 u80 80),(R u65 Z25 65)⟩,⟨(R Z747 u47 47),Z4318,Z7833,(R Z747 u47 47)⟩,⟨(R u60 Z1426 60),Z5226,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6112 u80 80),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩⟩,⟨⟨(R u72 Z174 72),Z3575,(R (R Z7201 u64 64) u80 80),(R u72 Z174 72)⟩,⟨Z988,Z4556,Z988,Z988⟩,⟨(R u93 Z1531 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2500 49),(R Z6310 u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3794,(R Z7442 u80 80),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 Z1136 88),(R (R Z4948 u56 56) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1815,Z5587,Z1815,Z1815⟩,⟨(R Z2677 u120 120),Z6516,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z548,Z4123,Z7562,Z548⟩,⟨Z1336,Z5079,Z1336,Z1336⟩,⟨Z1976,(R (R Z5784 u56 56) u120 120),Z1976,Z1976⟩,⟨(R Z2994 u124 124),Z6714,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,Z7010,(R u1 Z42 1)⟩,⟨Z790,Z4378,Z790,Z790⟩,⟨Z1453,Z5266,Z1453,Z1453⟩,⟨(R u109 Z2320 109),Z6160,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3618,(R Z7298 u80 80),(R u65 Z233 65)⟩,⟨Z1019,Z4616,Z1019,Z1019⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5443,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2521 113),(R Z6344 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z460,Z3868,(R Z7462 u80 80),Z460⟩,⟨(R u88 Z1175 88),(R (R Z4975 u56 56) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1848,Z5619,Z1848,Z1848⟩,⟨(R Z2755 u56 56),Z6564,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z567,Z4166,Z7707,Z567⟩,⟨Z1358,Z5106,Z1358,Z1358⟩,⟨(R (R Z2056 u8 8) u56 56),Z5968,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z3049 u124 124),(R Z6783 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R Z7076 u80 80),(R u1 Z89 1)⟩,⟨Z894,Z4447,Z894,Z894⟩,⟨(R (R u29 Z1483 29) u61 61),Z5322,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2357 109),Z6212,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3672,Z7358,(R u72 Z284 72)⟩,⟨Z1035,Z4905,Z1035,Z1035⟩,⟨(R u88 Z1643 88),(R (R Z5495 u56 56) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2553 113),Z6386,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z496,(R (R Z3959 u56 56) u120 120),(R (R Z7488 u64 64) u80 80),Z496⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5000,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5667,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2803 39),Z6608,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u108 Z600 108),Z4203,(R Z7740 u64 64),(R u108 Z600 108)⟩,⟨Z1385,Z5139,Z1385,Z1385⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6010,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6817 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R Z7136 u64 64),(R u65 Z127 65)⟩,⟨Z945,Z4507,Z945,Z945⟩,⟨(R u93 Z1499 93),Z5357,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6260,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R u39 Z319 39),Z3735,(R Z7409 u80 80),(R u39 Z319 39)⟩,⟨Z1113,Z4926,Z1113,Z1113⟩,⟨(R Z1734 u42 42),Z5537,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2602 113),Z6430,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z521,Z4081,Z7533,Z521⟩,⟨(R u93 Z1292 93),(R (R Z5047 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1950,Z5719,Z1950,Z1950⟩,⟨(R u113 Z2933 113),Z6676,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z682,Z4247,Z7785,Z682⟩,⟨Z1410,(R (R Z5188 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u108 Z2217 108),Z6060,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6873 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,(R Z6942 u80 80),(R u65 Z29 65)⟩,⟨(R Z771 u80 80),Z4328,(R Z7839 u64 64),(R Z771 u80 80)⟩,⟨Z1430,Z5233,Z1430,Z1430⟩,⟨(R (R u108 Z2293 108) u124 124),Z6130,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩⟩,⟨⟨(R u72 Z184 72),Z3585,Z7209,(R u72 Z184 72)⟩,⟨Z993,(R (R Z4576 u56 56) u120 120),Z993,Z993⟩,⟨(R u93 Z1535 93),Z5418,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R Z6318 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3810,(R Z7447 u80 80),(R u1 Z408 1)⟩,⟨Z1146,Z4955,Z1146,Z1146⟩,⟨Z1821,(R (R Z5594 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2682 49),Z6528,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z555,Z4132,(R Z7587 u64 64),Z555⟩,⟨Z1344,Z5089,Z1344,Z1344⟩,⟨(R u39 Z1987 39),Z5809,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u60 Z3003 60),Z6744,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,Z7027,(R u65 Z62 65)⟩,⟨(R Z799 u8 8),Z4402,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1463 u124 124),Z5279,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2324 109),(R Z6174 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z256,Z3633,(R Z7305 u80 80),Z256⟩,⟨Z1023,(R (R Z4679 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u93 Z1590 93),Z5458,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6352,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z473,Z3876,(R (R Z7467 u64 64) u80 80),Z473⟩,⟨(R u88 Z1180 88),Z4981,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z1853 108),(R (R Z5639 u56 56) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2770,Z6578,Z2770,Z2770⟩⟩,⟨⟨Z573,Z4171,Z7719,Z573⟩,⟨Z1363,Z5116,Z1363,Z1363⟩,⟨(R (R Z2077 u103 103) u120 120),Z5978,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z3056 60),(R Z6789 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3467,Z7082,(R u1 Z99 1)⟩,⟨Z906,(R (R Z4455 u56 56) u120 120),Z906,Z906⟩,⟨(R u93 Z1487 93),Z5330,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6224,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3684,Z7386,(R u72 Z288 72)⟩,⟨(R u29 Z1050 29),Z4909,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1655 u80 80),(R (R Z5504 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R Z6398 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4054,Z7495,(R u106 Z500 106)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5007,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1924,(R (R Z5676 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6620,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4212,(R Z7747 u64 64),(R u108 Z607 108)⟩,⟨Z1391,Z5146,Z1391,Z1391⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6018,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3198,Z6839,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z139,Z3512,Z7165,Z139⟩,⟨Z962,Z4529,Z962,Z962⟩,⟨(R u29 Z1503 29),(R (R Z5369 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 Z2467 108),Z6274,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u72 Z329 72),Z3758,(R Z7415 u80 80),(R u72 Z329 72)⟩,⟨(R Z1118 u24 24),Z4932,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1750,Z5546,Z1750,Z1750⟩,⟨(R u113 Z2612 113),Z6444,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z531,Z4098,Z7537,Z531⟩,⟨Z1309,Z5059,Z1309,Z1309⟩,⟨Z1960,(R (R Z5739 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u60 Z2950 60),Z6682,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z689,Z4274,(R Z7790 u64 64),Z689⟩,⟨Z1414,Z5203,Z1414,Z1414⟩,⟨(R u108 Z2222 108),Z6070,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6879,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38717 ok38717)
