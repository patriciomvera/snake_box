import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s29263 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408215) (lf 9076734941847163109446) (lf 90119)) (node (lf 1062952877763625100) (lf 1135001672419213342) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323589) (lf 9298167931624653324364) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 9002749776382260445198) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 5235040286) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 864785691287486508) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 936833944576983060) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124990184) (lf 8707800033984021921814) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963853893275631750) (lf 963875879145463872) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1007659) (lf 8855392014166615818286) (lf 1007659) (lf 1007659)) (node (lf 1008925627905638552) (lf 1044943975603830854) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 139104664527037) (lf 134155988795496) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 56628540203047) (lf 83567715794968) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 1008906378532208694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 8560172030501967134728) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 972885277557686320) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 9003074071839315427408) (lf 1409359877)) (node (lf 131403384938639) (lf 1080963973643681822) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 9298239993616737894484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 107762072190996) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222795) (lf 918828887084204067) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 8265060173910305767468) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 12349038648) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329169461) (lf 135250937036836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028832560988168) (lf 123151745351747) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532541) (lf 864790089736650804) (lf 532541) (lf 532541)) (node (lf 1827019) (lf 81372987424776) (lf 1827019) (lf 1827019)) (node (lf 925793) (lf 972867685371478052) (lf 925793) (lf 925793))) (node (node (lf 7046832167) (lf 8855220865286147522584) (lf 7046832167) (lf 7046832167)) (node (lf 126457193447558) (lf 1135012667535720512) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693605) (lf 8707836055084459556872) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 1062968266563715120) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333678124) (lf 963882476215304222) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16174948557) (lf 891797947497889800) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 8707691946493453205524) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 918841538044854318) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 810743595270570030) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571270) (lf 891802896575283236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 15972810800) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269899) (lf 1135019269370642508) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 8855355988668131672116) (lf 4362592303) (lf 4362592303)) (node (lf 1024093) (lf 135249057988616) (lf 1024093) (lf 1024093)) (node (lf 3326217) (lf 8707836070477622345764) (lf 3326217) (lf 3326217))) (node (node (lf 1400875) (lf 7896071238244798824472) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 8265105220901695832128) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 6789140486433576091660) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 8560226100085774745656) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 918841536568459288) (lf 13355835527) (lf 13355835527)) (node (lf 93089501971846011145191444) (lf 7527055302971760164908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 1071941932861472780) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 135249997512726) (lf 7584194665) (lf 7584194665))) (node (node (lf 954846693886673028) (lf 878307492667850806) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719513) (lf 7896071250339426730030) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401625) (lf 114359611818032) (lf 5973401625) (lf 5973401625)) (node (lf 7986683961) (lf 135253084520516) (lf 7986683961) (lf 7986683961))) (node (node (lf 1400995) (lf 1135023667417153620) (lf 1400995) (lf 1400995)) (node (lf 12953567420) (lf 7527136373262611120182) (lf 12953567420) (lf 12953567420)) (node (lf 1843423) (lf 9002758780282980319240) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 7969885243834116915238) (lf 3375389) (lf 3375389))) (node (node (lf 59926403915789) (lf 1008889885857792024) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 1135023662652096584) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957033582820) (lf 90169483231246) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539277) (lf 9076689904751377694788) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 8707908146763358076998) (lf 1204357)) (node (lf 61026184060971) (lf 1080959575597105182) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854109071898132676) (lf 1135023662652096590) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 7969741115451901263886) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167751181) (lf 123151745310750) (lf 5167751181) (lf 5167751181)) (node (lf 93694038668630720082395158) (lf 8265006130714777223212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 747682760361295894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506990739664) (lf 9003083047152732979222) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1253401) (lf 1080969471201927232) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 9298122879135705120814) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 1044953871208480856) (lf 761939) (lf 761939)) (node (lf 139104060407996) (lf 135255903092846) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 127005875298439) (lf 1080947480969068568) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026937276964839618) (lf 8855392018564662329398) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876131) (lf 7674737322161552801800) (lf 1876131) (lf 1876131)) (node (lf 3506477) (lf 1098986069003108400) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 9076843038133824847960) (lf 4630683653)) (node (lf 1071961176664260750) (lf 105558351282206) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 9298240000213807661152) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 129752305074196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14026924173) (lf 94563235029036) (lf 14026924173) (lf 14026924173)) (node (lf 7010591510958326464662) (lf 1080958476085739564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 13959913552) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461525) (lf 114360350015526) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119307280507017) (lf 138546787188803) (lf 119307280507017) (lf 119307280507017)) (node (lf 499757) (lf 8855301945472603127860) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 7674521149379438624776) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 7305739405685070168100) (lf 3187075) (lf 3187075))) (node (node (lf 3825606693) (lf 810731500642664472) (lf 3825606693) (lf 3825606693)) (node (lf 48933166964805) (lf 8265060184905422045248) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 81373255860236) (lf 15906709733) (lf 15906709733)) (node (lf 3506487) (lf 1071984262045827120) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 117653516173342) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 698136016963354636) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 8560262109091584475156) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704458261) (lf 1008901980485607470) (lf 5704458261) (lf 5704458261)) (node (lf 3825655833) (lf 9297969756748374245422) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 1107975678689460260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 114361557975096) (lf 16577650871) (lf 16577650871))) (node (node (lf 156136825651212) (lf 123151745400899) (lf 156136825651212) (lf 156136825651212)) (node (lf 4228243487) (lf 1080962874132250676) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 7231862342004387381256) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 828753594659766310) (lf 3293453) (lf 3293453))) (node (node (lf 15772000427) (lf 83568118792216) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 9298167925027583557696) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 972854491231944716) (lf 15638257831) (lf 15638257831)) (node (lf 3162439) (lf 9002983986652628320312) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 963877532842246168) (lf 1122313) (lf 1122313)) (node (lf 101716973740197) (lf 6715425585324827770924) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 747682759824424974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194609) (lf 7305649325995941199894) (lf 7584194609) (lf 7584194609))) (node (node (lf 1237015) (lf 1008906378532118582) (lf 1237015) (lf 1237015)) (node (lf 101717040857240) (lf 963865983540854830) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973385289) (lf 882806692436803640) (lf 5973385289) (lf 5973385289)) (node (lf 7852597337) (lf 129755660517446) (lf 7852597337) (lf 7852597337))) (node (node (lf 88255274414894044026257412) (lf 1135024762163740739) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 8265006136212335362102) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 936823494652854280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490077) (lf 8781623047872106397734) (lf 3490077) (lf 3490077))) (node (node (lf 90673421238059478307651596) (lf 8265096191712208519192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 1135030259721961544) (lf 59928820162573) (lf 59928820162573)) (node (lf 16108036326) (lf 107761669537806) (lf 16108036326) (lf 16108036326)) (node (lf 3457359) (lf 9002947964452679057476) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 8560262142076933308496) (lf 1204359)) (node (lf 25841409253391) (lf 98961281417246) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 1080987063388209230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 8560262105793049591822) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988677) (lf 138551552344094) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407757334) (lf 954857684640268332) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 1044920335768289302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 107763145932836) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301641) (lf 112155286896707) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 7084369478396991160372) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 1108013062084804712) (lf 1007711) (lf 1007711)) (node (lf 16510730430) (lf 7231871364596804927524) (lf 16510730430) (lf 16510730430))) (node (node (lf 1035927981061849222) (lf 7895981166252251250712) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 9298167919530025418806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 9002902895471056437256) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 1062958370958917680) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 9003074085033454960744) (lf 13221568645)) (node (lf 62125695688749) (lf 1080969471201902622) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192783) (lf 698136016694919176) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298226494919463764140) (lf 9002749779680795328532) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114358739894408) (lf 1008913530458210348) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653869361651826838) (lf 9298113870836938735660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 15838961772) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980628) (lf 135251071254566) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 119309428007061) (lf 954875276826345539) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 954862082686779444) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 9127198728) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 7969876235535350530084) (lf 3293443) (lf 3293443))) (node (node (lf 7046897701) (lf 7084369463003828371480) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874311) (lf 963875879145553984) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 9395634188) (lf 16443613413) (lf 16443613413)) (node (lf 3473723) (lf 7305793459875714990136) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 1008922871206674462) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 747682759690207244) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 10066722838) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516071190675) (lf 878307492533633076) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 7896026214343152943150) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603593) (lf 891803996086911014) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913385) (lf 135252279214136) (lf 7986913385) (lf 7986913385))) (node (node (lf 1288081172555022350) (lf 138546787237955) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12819292335) (lf 9298113875234985246772) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 9002749773083725561864) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 1098969576328527910) (lf 3277077) (lf 3277077))) (node (node (lf 1417261) (lf 1134990677303164952) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 1135019264605519944) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781959) (lf 8707691942095406694412) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 9076843020541638803512) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10268778629) (lf 1134990677303123992) (lf 10268778629) (lf 10268778629)) (node (lf 134702859460773) (lf 7822230229749414133804) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400518164) (lf 1071941932995690510) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129454063665) (lf 1071939182068629526) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447049751) (lf 105557948653632) (lf 47832447049751) (lf 47832447049751)) (node (lf 499763) (lf 8265060175009817395246) (lf 499763) (lf 499763)) (node (lf 53332287234073) (lf 891820486613844036) (lf 53332287234073) (lf 53332287234073)) (node (lf 860217) (lf 129756331606096) (lf 860217) (lf 860217))) (node (node (lf 810742502000967812) (lf 1080987068958376032) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 100060793208886) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 1098953083654111240) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440927) (lf 882806686598234160) (lf 3440927) (lf 3440927))) (node (node (lf 130303739125925) (lf 8855446045267516456984) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 1135019264605536332) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 6125057700878335901710) (lf 15906726091) (lf 15906726091)) (node (lf 3211601) (lf 8781623064364780814404) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 8781695128555888640080) (lf 1597587)) (node (lf 91277957880799342247591950) (lf 864791188308672542) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 61028331806735) (lf 8855401042256591503444) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 7969669061156398088212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 864785690951942188) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1135001672419442732) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 11141341222) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852679253) (lf 127554355527716) (lf 7852679253) (lf 7852679253))) (node (node (lf 48932092846101) (lf 116553870278723) (lf 48932092846101) (lf 48932092846101)) (node (lf 855787295240175770) (lf 8264961099116549947444) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 6051171642093026263048) (lf 1810643) (lf 1810643)) (node (lf 1024113) (lf 8707610890496253411364) (lf 1024113) (lf 1024113))) (node (node (lf 2617548809) (lf 6641611576436974796824) (lf 2617548809) (lf 2617548809)) (node (lf 98531217821735768159698950) (lf 954868679756546112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 8707800026287440527368) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 1062963868517138480) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 123151745351710) (lf 4362477613) (lf 4362477613)) (node (lf 12396716473473078771788) (lf 747682759421771784) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 110620845065368920025317422) (lf 1098959680723877908) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 1135014320024813612) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 8855446056262632734764) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 90170355744804) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041811574325428) (lf 13959299120) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 972878684850667668) (lf 1008918479804039244) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091053) (lf 1135006070465953844) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 114358336749576) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 7969885242734605287460) (lf 3514795) (lf 3514795))) (node (node (lf 7046832137) (lf 864774696171208728) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 7896161332227578953792) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 118756651761676) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 9002893914660080746552) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 864774695835664408) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 1135024762163740702) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972369429) (lf 891797947766325260) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856913489) (lf 114359276273686) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108257235077) (lf 1008913530995081268) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543129) (lf 864786790799114286) (lf 4362543129) (lf 4362543129)) (node (lf 6510288983) (lf 1098969578946330662) (lf 6510288983) (lf 6510288983)) (node (lf 974937) (lf 127556503011396) (lf 974937) (lf 974937))) (node (node (lf 303139) (lf 1008922871206674499) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 8855446060660679245876) (lf 4362543153) (lf 4362543153)) (node (lf 6376054863) (lf 7305658325498614562824) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 9002839861568947552294) (lf 3424537) (lf 3424537))) (node (node (lf 59926403964941) (lf 8855355973274968883224) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 138546787237960) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 8707836057283482812428) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 7969885260326791331908) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9597722763) (lf 107215269134366) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 7084369473998944649260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 747682760227078164) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107217) (lf 8560172038198548529174) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615582834823) (lf 105558351306816) (lf 100615582834823) (lf 100615582834823)) (node (lf 516139) (lf 1008901980485697582) (lf 516139) (lf 516139)) (node (lf 119311441764505) (lf 1062957274601717828) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007731) (lf 134154915053656) (lf 1007731) (lf 1007731))) (node (node (lf 8412526040113556504708) (lf 1135039060579942512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 7896125297933001785398) (lf 1613893) (lf 1613893)) (node (lf 123709823844560) (lf 8560117987306438590472) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309861) (lf 1062950674377408560) (lf 3309861) (lf 3309861))) (node (node (lf 846771849111306380) (lf 864785690750451742) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 8265105227498765598796) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 7305649321597894688782) (lf 15772246187) (lf 15772246187)) (node (lf 3424597) (lf 7969930297422576746566) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 8560262136579375169606) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 864786790262095902) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 9298239989218691383372) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930605) (lf 9076536752677232869390) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 13086867486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 7527136367765052981292) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 1044920335634071572) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587536) (lf 9002947939163911618582) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963870386017198226) (lf 963877535526600768) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11585104751533025017898) (lf 9298113871936450363438) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 119311374647448) (lf 1062958374113345606) (lf 119311374647448) (lf 119311374647448)) (node (lf 139104597410012) (lf 135255500439656) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 88859811120685952352403462) (lf 918817891967811608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 1080963973643878454) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 8707745983091911983112) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 1044942872669356080) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 8707908156658962727000) (lf 1409392645)) (node (lf 855780147877691534) (lf 1135007169977434142) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465358) (lf 8855446079352376918102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 114359142055956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222791) (lf 918828892922937388) (lf 11745222791) (lf 11745222791)) (node (lf 105015642742935) (lf 8855355984270085161004) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 13154607172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576213) (lf 11140464678) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330573028832560971784) (lf 123158389325896) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 7822284277342989189172) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 8559955857719852957704) (lf 1826971) (lf 1826971)) (node (lf 925761) (lf 1044925280483147812) (lf 925761) (lf 925761))) (node (node (lf 3825524745) (lf 9297942723055982067736) (lf 3825524745) (lf 3825524745)) (node (lf 1035945575395639430) (lf 918839882334961728) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 8707908112678497615880) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 1071975465952673840) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 1008918473160097822) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 1044920334828765192) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 8560181044298291658772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 95668451000366) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 810743595673223214) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 1044925283906158628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 16509747248) (lf 16577880247) (lf 16577880247))) (node (node (lf 156134677839884) (lf 116553870327875) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592287) (lf 9298077846437966217268) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 9002983975657512042532) (lf 3178765) (lf 3178765))) (node (node (lf 3154485291) (lf 8265006119719660945432) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 8855401031261475225664) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 7969732107153134878732) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 8707800052675719594040) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 107212584894488) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337380) (lf 783720898397323308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 1098963530625744908) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695761) (lf 6125057705276382412822) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087250813074) (lf 107214598111286) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115288703129) (lf 8265006131814288850990) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332425) (lf 127553751547952) (lf 53332287332425) (lf 53332287332425)) (node (lf 958569) (lf 114362497499206) (lf 958569) (lf 958569))) (node (node (lf 1466531) (lf 1008923970718318659) (lf 1466531) (lf 1466531)) (node (lf 12953567416) (lf 864791189248278582) (lf 12953567416) (lf 12953567416)) (node (lf 1827031) (lf 828737101985349640) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 8707800042780114944038) (lf 3391773) (lf 3391773))) (node (node (lf 90671650296583557193433100) (lf 1080947480969461784) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 1008923970718318664) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957033582820) (lf 91268994875406) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359055) (lf 7969930296323065118788) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 8781695123058330501190) (lf 1335429)) (node (lf 26941189316623) (lf 1135002771930857502) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 1008923970718318670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016382146554406048989228) (lf 828740400520232974) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121270128132100) (lf 123158389325854) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855654) (lf 8855301941074556616748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 85222217875478) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 91270471270436) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 1080971125838446656) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 8855446057362144362542) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 1062977065811017832) (lf 761931) (lf 761931)) (node (lf 1139544861982818492) (lf 135256305746036) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 819750800901554310) (lf 1134990677302820888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 954875284410613892) (lf 8265105215404137693238) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925351) (lf 7969885227341442498568) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 936857579513495600) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 8781713147352444665944) (lf 9463472261)) (node (lf 1071961176664227982) (lf 954868679756480542) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434573) (lf 85221278965768) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 134150351650836) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14026924169) (lf 107213927071788) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651925158) (lf 1135001672419491884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038389123694614) (lf 14496784472) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461493) (lf 118758396592166) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007063) (lf 138551552344136) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107757) (lf 9298023803242437673012) (lf 8389107757) (lf 8389107757)) (node (lf 999920077649821850) (lf 8559964864919107715080) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3195139) (lf 7969822192339821985828) (lf 3195139) (lf 3195139))) (node (node (lf 3288637449) (lf 8264952076524132401176) (lf 3288637449) (lf 3288637449)) (node (lf 57729259987013) (lf 8855355995265201438784) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 6789068428839538032652) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 1099005860212703280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 123151745400862) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 698139315498287116) (lf 16309199059) (lf 16309199059)) (node (lf 1080995317913796782) (lf 9002983966861419020308) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5704425477) (lf 1008913530592428078) (lf 5704425477) (lf 5704425477)) (node (lf 4362543157) (lf 7084369475098456277038) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 91269867372582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 118759604551736) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1279072875734794252) (lf 123158389325902) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953575607) (lf 1135006070466002996) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 7969732104954111623176) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 882796790993518630) (lf 3211535) (lf 3211535))) (node (node (lf 11745452171) (lf 954846689523990552) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 9298239982621621616704) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 7231952416195958210572) (lf 16577847527) (lf 16577847527)) (node (lf 3211591) (lf 9076770962947600744504) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899151881) (lf 1008889885857701912) (lf 4899151881) (lf 4899151881)) (node (lf 134702322573477) (lf 7084360466799689891884) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 85221681004558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 8781388851895389683734) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 30238650343447) (lf 1008913531129298998) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565532897432) (lf 1008901980485648430) (lf 105565532897432) (lf 105565532897432)) (node (lf 48933972287513) (lf 1044936279022436408) (lf 48933972287513) (lf 48933972287513)) (node (lf 7852597305) (lf 135253218738246) (lf 7852597305) (lf 7852597305))) (node (node (lf 99517413499013) (lf 1135024766928781398) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 8855301946572114755638) (lf 581699) (lf 581699)) (node (lf 123710025179345) (lf 972852292208689160) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522845) (lf 9002983976757023670310) (lf 3522845) (lf 3522845))) (node (node (lf 90673421238057828838834188) (lf 8855392002071987912728) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 1135039055815114824) (lf 59928551661581) (lf 59928551661581)) (node (lf 16108036324) (lf 127552879132686) (lf 16108036324) (lf 16108036324)) (node (lf 3490127) (lf 9076734940747651481668) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 8707836094666878156880) (lf 1597575)) (node (lf 61026049777679) (lf 1008905279020367902) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 1135030259721961550) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 8707836058382994440206) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758472325) (lf 783720904101576748) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957927) (lf 963864884029227052) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 1071941933532561430) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880243) (lf 108862657576996) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346057) (lf 112163272884296) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 819754093060210740) (lf 1466539) (lf 1466539)) (node (lf 1007699) (lf 1099008061853302892) (lf 1007699) (lf 1007699)) (node (lf 16510599358) (lf 7305658340891777351716) (lf 16510599358) (lf 16510599358))) (node (node (lf 8486322024707295297670) (lf 8264916047727113371672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 9298239977124063477814) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 9076689871766028861448) (lf 1990891) (lf 1990891)) (node (lf 3326257) (lf 1071965570347876400) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 9076897090125446414440) (lf 10000375941)) (node (lf 4362477615) (lf 1135012667535654942) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395977) (lf 698140414741495816) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 6789149498030877360148) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13959807116) (lf 1080958476085649452) (lf 13959807116) (lf 13959807116)) (node (lf 9076653868811560468630) (lf 8265105209906579554348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 15973179502) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980596) (lf 12348489776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119309428007049) (lf 963882476215304259) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980123837) (lf 963869282075738164) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 101164197019656) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 8560172045895129923620) (lf 3350935) (lf 3350935))) (node (node (lf 7046733833) (lf 8264961083723387158552) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453641) (lf 1008911876090347584) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 107761535320076) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 7674728341350577111096) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 774702703288090648) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 1080980466318344222) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 85221546786828) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 101165136543766) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235091) (lf 107214463893556) (lf 117108257235091) (lf 117108257235091)) (node (lf 466997) (lf 8264961095818015064110) (lf 466997) (lf 466997)) (node (lf 5973401685) (lf 1044926383417786406) (lf 5973401685) (lf 5973401685)) (node (lf 7986913369) (lf 108864805060676) (lf 7986913369) (lf 7986913369))) (node (node (lf 1288081174635470870) (lf 138551552344142) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1564855) (lf 8265105214304626065460) (lf 1564855) (lf 1564855)) (node (lf 6510338135) (lf 747672308155727880) (lf 6510338135) (lf 6510338135)) (node (lf 3162391) (lf 7231952430489609371686) (lf 3162391) (lf 3162391))) (node (node (lf 26941055131685) (lf 918817892102406168) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 117653516173384) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 8560172032700990390284) (lf 16577781927) (lf 16577781927)) (node (lf 3375433) (lf 9003083065844430651448) (lf 3375433) (lf 3375433)))) (node (node (node (lf 83572078723204) (lf 94568939094046) (lf 83572078723204) (lf 83572078723204)) (node (lf 134702322458773) (lf 8264952087519248678956) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530437) (lf 698140415546802196) (lf 119311307530437) (lf 119311307530437)) (node (lf 7583965233) (lf 7969822184643240591382) (lf 7583965233) (lf 7583965233))) (node (node (lf 84023517546404981246148614) (lf 107215269199936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499755) (lf 9298077843139431333934) (lf 499755) (lf 499755)) (node (lf 6510288921) (lf 936856485035114564) (lf 6510288921) (lf 6510288921)) (node (lf 7047159865) (lf 135253889826896) (lf 7047159865) (lf 7047159865))) (node (node (lf 1026919682631049378) (lf 1135030259721961539) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 1008906378532159542) (lf 1630403) (lf 1630403)) (node (lf 123709958095064) (lf 7231952413996934955016) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473695) (lf 936849882931986480) (lf 3473695) (lf 3473695))) (node (node (lf 103915460010125) (lf 9298167903037351002136) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 8265096220299510841420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 738668407435853838) (lf 15906726059) (lf 15906726059)) (node (lf 3244369) (lf 9002983993249698086980) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 9003056057440805912656) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 100060390408222) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 43435743043599) (lf 9298122900026426048596) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823917) (lf 90169885884436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43433863667727) (lf 878307491996762156) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 918828887218683948) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1269808) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566549) (lf 129753378816036) (lf 8389566549) (lf 8389566549))) (node (node (lf 48932092846089) (lf 116561319460936) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 8855256909476329340980) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 6124958618387998687240) (lf 1810635) (lf 1810635)) (node (lf 1024097) (lf 9002758795676143108132) (lf 1024097) (lf 1024097))) (node (node (lf 7046750245) (lf 7084333434206809341976) (lf 7046750245) (lf 7046750245)) (node (lf 127008023044231) (lf 963875879145504832) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 9002947931467330224136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473717) (lf 1071971067906097200) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 7583703085) (lf 131948912115742) (lf 7583703085) (lf 7583703085)) (node (lf 12396716473473078771784) (lf 85221278351368) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13503521126143398363182) (lf 7231952420594004721684) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10134659219) (lf 878300895061114926) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 9298167914032467279916) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415255) (lf 828752501791981604) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 14496235568) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667656) (lf 1080976068271767619) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1135012671898681516) (lf 7822338320538517733428) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 761941) (lf 118756383326216) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 8560181053094384680996) (lf 3547567) (lf 3547567))) (node (node (lf 7046897673) (lf 7527136356769936703512) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852101) (lf 8265096213702441074752) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 127552744914956) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 7674737348549831868472) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 878307490654584856) (lf 13355786375) (lf 13355786375)) (node (lf 31339638464533) (lf 1080987063388209182) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 936833944040112140) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856913457) (lf 118757322850326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136316053) (lf 1080962874132160564) (lf 117110136316053) (lf 117110136316053)) (node (lf 466969) (lf 7527136368864564609070) (lf 466969) (lf 466969)) (node (lf 53332287348761) (lf 101165472088112) (lf 53332287348761) (lf 53332287348761)) (node (lf 974905) (lf 129755526299716) (lf 974905) (lf 974905))) (node (node (lf 319523) (lf 1008922877850550356) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 9298167918430513791028) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054815) (lf 7969741112153366380552) (lf 6376054815) (lf 6376054815)) (node (lf 3473689) (lf 7969876236634862157862) (lf 3473689) (lf 3473689))) (node (node (lf 26941055082509) (lf 9298077831044803428376) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 963886874261880904) (lf 15772246155) (lf 15772246155)) (node (lf 7584161865) (lf 8707908114877520871436) (lf 7584161865) (lf 7584161865)) (node (lf 3440973) (lf 8560181070686570725444) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13624254603) (lf 4832387102) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 819749695013699628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007239381) (lf 85222083657748) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192074449) (lf 7674737329858134196246) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118207768879239) (lf 107215269249088) (lf 118207768879239) (lf 118207768879239)) (node (lf 1007679) (lf 1080959575597367342) (lf 1007679) (lf 1007679)) (node (lf 123709622509721) (lf 1071964473856475204) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072701) (lf 135254426697816) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 774702701744472088) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 7305793433487435923464) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 1098979471933243440) (lf 3326245) (lf 3326245))) (node (node (lf 1062952877763674276) (lf 918828887084204062) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724082829) (lf 8855401037858544992332) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986469458493610) (lf 7969732108252646506510) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3490133) (lf 8560226107782356140102) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 1106053) (lf 3473751) (lf 8707836089169320017990) (lf 1106053)) (node (lf 26941189349415) (lf 95662343831582) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 1008922871206674510) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 747675606690611214) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 116553870237726) (lf 1155085) (lf 1155085)) (node (lf 65424767508503) (lf 7822284272944942678060) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 10403102742) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990160) (lf 8560262110191096102934) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 963870386017198214) (lf 1008911876090257472) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564861) (lf 8265105211006091182126) (lf 1564861) (lf 1564861)) (node (lf 123159866687640) (lf 1044949473161969744) (lf 123159866687640) (lf 123159866687640)) (node (lf 139104597409980) (lf 134156257230956) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 100617059360903) (lf 83568118448152) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 1135007169977630774) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 9002893888271801679880) (lf 1990885) (lf 1990885)) (node (lf 3440941) (lf 1062957271447273520) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 8781695132953935151192) (lf 4630618117)) (node (lf 1071961176664260774) (lf 105557948629022) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 9298167937122211463254) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 118757188632596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95667109314694) (lf 918841537910636588) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505322663) (lf 9298077842039919706156) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 13154345028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 101166210285606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122774184073) (lf 131948912115779) (lf 84122774184073) (lf 84122774184073)) (node (lf 499765) (lf 7896071253637961613364) (lf 499765) (lf 499765)) (node (lf 1728715) (lf 82472499068936) (lf 1728715) (lf 1728715)) (node (lf 794689) (lf 1071946878650023972) (lf 794689) (lf 794689))) (node (node (lf 7046897703) (lf 6715425574329711493144) (lf 7046897703) (lf 7046897703)) (node (lf 1035945575395639430) (lf 7822338327135587500096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 8781695088973470040072) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 1098997064119550000) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 1080976068271767582) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1071941932593037320) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 9002902902068126203924) (lf 16175194287) (lf 16175194287))) (node (node (lf 5704425491) (lf 107214061289518) (lf 5704425491) (lf 5704425491)) (node (lf 3825655833) (lf 8264952088618760306734) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571222) (lf 1062939682415673380) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 107764488110136) (lf 16577781975) (lf 16577781975))) (node (node (lf 156136825323532) (lf 117653516173379) (lf 156136825323532) (lf 156136825323532)) (node (lf 4228309039) (lf 963869282075787316) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 738665108900970504) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 8707908128071660404772) (lf 3195149) (lf 3195149))) (node (node (lf 11745468587) (lf 8855301930079440338968) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 9298122889031309770816) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 8560027917512914272268) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 9002947957855609290808) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 954846689523949592) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 8264925065921484406828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 698140415144149006) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 6789140491931134230550) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087049461892) (lf 107214598160438) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 8855301942174068244526) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288981) (lf 129752774836272) (lf 6510288981) (lf 6510288981)) (node (lf 958553) (lf 118760544075846) (lf 958553) (lf 958553))) (node (node (lf 1351717) (lf 1008923977362178134) (lf 1351717) (lf 1351717)) (node (lf 12953551032) (lf 7822284278442500816950) (lf 12953551032) (lf 12953551032)) (node (lf 1843297) (lf 882780298319101960) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 8560262118987189125158) (lf 3440925) (lf 3440925))) (node (node (lf 90673421238059478307651620) (lf 1134990677303214104) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 1080981565829988424) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033582820) (lf 9529851918) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408207) (lf 8560226106682844512324) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 9003056051943247773766) (lf 1597573)) (node (lf 61026184060967) (lf 864790088797028382) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707800064226900869260) (lf 1080981565829988430) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 972855590743572494) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11610988683) (lf 131948912074782) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 9298023798844391161900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 882790749182656534) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111830139851395719213236274) (lf 11006246948) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 31337759301653) (lf 1135012667535679552) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 9298167915131978907694) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 1071984265065775208) (lf 1007709) (lf 1007709)) (node (lf 16577847487) (lf 747687701318516772) (lf 16577847487) (lf 16577847487))) (node (node (lf 1035927981531652258) (lf 7084324427007554584600) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026932878448541828) (lf 8855401025763917086774) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 8560181037701221892104) (lf 1990887) (lf 1990887)) (node (lf 3457327) (lf 972886377069330480) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 9076897081329353392216) (lf 10000343173)) (node (lf 3288719405) (lf 963875879145439262) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412361) (lf 108862054031430) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 135249863294996) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026907785) (lf 1008900885470511148) (lf 14026907785) (lf 14026907785)) (node (lf 9076653869361651925142) (lf 8265096202707324796972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 14496522328) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664330421) (lf 127554489745446) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715094446217) (lf 112155421147203) (lf 101715094446217) (lf 101715094446217)) (node (lf 1024061) (lf 918833285130944564) (lf 1024061) (lf 1024061)) (node (lf 1810525) (lf 90169080578056) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 8560118002699601379364) (lf 3219847) (lf 3219847))) (node (node (lf 7046832165) (lf 8855247886883911794712) (lf 7046832165) (lf 7046832165)) (node (lf 40136939708425) (lf 9298077853035035983936) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 7231790286609372577804) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 1108013059601662000) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 131948912164894) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 10403020812) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 90170020102166) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 1135002771931029550) (lf 5704687637) (lf 5704687637)) (node (lf 35737953542169) (lf 819750794525327406) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 828753601303609382) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 127555697705016) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 34636696838159) (lf 131948912164931) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575599) (lf 8265096207105371308084) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 8560027915313891016712) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 972868784883105830) (lf 3244303) (lf 3244303))) (node (node (lf 15772016811) (lf 1008889885857742872) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 1008918473160097864) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 7674674273965792755724) (lf 16040911047) (lf 16040911047)) (node (lf 3227975) (lf 8781695115361749106744) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205143286557491204) (lf 1008913529116033048) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716973625493) (lf 810742495758942252) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 882790748645785614) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584161873) (lf 9002749780780306956310) (lf 7584161873) (lf 7584161873))) (node (node (lf 47830836387863) (lf 1080963973643788342) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532881048) (lf 1080959575597318190) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973385241) (lf 1071957876786708536) (lf 5973385241) (lf 5973385241)) (node (lf 7852466233) (lf 118761215164496) (lf 7852466233) (lf 7852466233))) (node (node (lf 125906229502117) (lf 1080987066810892384) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 9298023804341949300790) (lf 614467) (lf 614467)) (node (lf 123709890961617) (lf 1044909887320358920) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359007) (lf 8707908129171172032550) (lf 3359007) (lf 3359007))) (node (node (lf 90673421238059478307602444) (lf 8265105198911463276568) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 1008918473160114252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939)) (node (lf 3539279) (lf 8560262135479863541828) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 9002983999846767853648) (lf 1204363)) (node (lf 91276186993368266130636814) (lf 1080962874132037662) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028331806791) (lf 1135039055815114830) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 8781623034677966864398) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758734477) (lf 878297596391964716) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091751) (lf 1008900880974020652) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1098963531296833558) (lf 1761367) (lf 1761367)) (node (lf 1108019665060905138) (lf 114360215797796) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 31337759285257) (lf 10939383880) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 7527091336166825705524) (lf 1466523) (lf 1466523)) (node (lf 12765696389844770111562) (lf 7969624018563054534664) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 15973728446) (lf 7969741127546529169444) (lf 15973728446) (lf 15973728446))) (node (node (lf 3288653861) (lf 8855211858086892765208) (lf 3288653861) (lf 3288653861)) (node (lf 47834058006599) (lf 918839882200711232) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 7969930263337716285448) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 1098987168514752560) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 7583703087) (lf 5235081246) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 10402988040) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 9002758786880050085908) (lf 1957999) (lf 1957999))) (node (node (lf 13959807112) (lf 1080971124496269356) (lf 13959807112) (lf 13959807112)) (node (lf 1515577) (lf 8855401020266358947884) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 16510050422) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513849524) (lf 13153894448) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 828746454143238280) (lf 1008918477656555596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 1008905279020531764) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 107761266884616) (lf 794717) (lf 794717)) (node (lf 3449251) (lf 8707745998485074772004) (lf 3449251) (lf 3449251))) (node (node (lf 3825606665) (lf 8855256894083166552088) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745223) (lf 1080969471202017344) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 108861046964236) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 878297595049787416) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579237) (lf 1008923970718318622) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 828747552983023628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946225) (lf 107762206408726) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283283) (lf 98961281540148) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639449) (lf 8855256906177794457646) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603545) (lf 1062940781927301158) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986913337) (lf 114362363281476) (lf 7986913337) (lf 7986913337))) (node (node (lf 1288081174635470862) (lf 963886874261880899) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564847) (lf 8855401024664405458996) (lf 1564847) (lf 1564847)) (node (lf 6510338127) (lf 6789149491433807593480) (lf 6510338127) (lf 6510338127)) (node (lf 3375385) (lf 8560118003799113007142) (lf 3375385) (lf 3375385))) (node (node (lf 59926672416811) (lf 7896125281440327368728) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 123151745400904) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 7969930265536739541004) (lf 15503777959) (lf 15503777959)) (node (lf 3457353) (lf 9076897063737167347768) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006739467) (lf 107213926793246) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 8855247897879028072492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771155) (lf 10403086356) (lf 134704738771155) (lf 134704738771155)) (node (lf 111225344864161882050265136) (lf 7305793441184017317910) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 100615582834835) (lf 918839882200670272) (lf 100615582834835) (lf 100615582834835)) (node (lf 1007677) (lf 954858784151945262) (lf 1007677) (lf 1007677)) (node (lf 5973286937) (lf 972885282054144068) (lf 5973286937) (lf 5973286937)) (node (lf 13872483031964266987576) (lf 127557845188696) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 1026915284114751620) (lf 1135030264486920288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 1080963973643829302) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 7305739390291907379208) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490079) (lf 972878680487821360) (lf 3490079) (lf 3490079))) (node (node (lf 130304812884133) (lf 9298239960631389061144) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 8855392030659290234956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943819) (lf 6789140487533087719438) (lf 16040943819) (lf 16040943819)) (node (lf 3375445) (lf 8707908145663846449220) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 9076843033735778336848) (lf 1089541)) (node (lf 91277957943850287122137102) (lf 918834384642424862) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 8855446078252865290324) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 9932505108) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593105863866925062) (lf 94568939323436) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802102669463) (lf 7822338316140471222316) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 1007664) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389566517) (lf 130852890460196) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330428896601853558792) (lf 117653516124227) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 864790089333997620) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 639585917098639368) (lf 1810587) (lf 1810587)) (node (lf 1024065) (lf 828752495148138532) (lf 1024065) (lf 1024065))) (node (node (lf 3825606695) (lf 783709902878392344) (lf 3825606695) (lf 3825606695)) (node (lf 126458200121538) (lf 1008911876090298432) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258181) (lf 9076734907762302648328) (lf 7047258181) (lf 7047258181)) (node (lf 3506485) (lf 1098992666072973360) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446957) (lf 138546787188766) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 828747552714588168) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194347) (lf 7305739396888977145876) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 864786790463569966) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 9298239971626505338924) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 828752499644497956) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 15570108464) (lf 7986896951) (lf 7986896951))) (node (node (lf 972878684850651272) (lf 1080976073842098252) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 7896125296833490157620) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 127552476479496) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 9002902910864219226148) (lf 3383707) (lf 3383707))) (node (node (lf 10920940896786177097736) (lf 864774696573861912) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 57729796874309) (lf 8855392024062220468288) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 129751768203276) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 8560181064089500958776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 107212584845336) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864341) (lf 1135030259721961502) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 1044920335097200652) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584210993) (lf 127553416003606) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136283269) (lf 1135006070465912884) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719541) (lf 864786791201767470) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 107762541953072) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 130855037943876) (lf 7986815065) (lf 7986815065))) (node (node (lf 1351843) (lf 1080980466318344259) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 9298239976024551850036) (lf 106115624304824) (lf 106115624304824)) (node (lf 6375989279) (lf 8560036922513145774088) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 8707745999584586399782) (lf 3490073) (lf 3490073))) (node (node (lf 59926672416805) (lf 954846689524039704) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 1008922871206674504) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 925801) (lf 6051198666989325418510) (lf 925801) (lf 925801)) (node (lf 3457357) (lf 8707755023276515573828) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11476787339) (lf 13086818334) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 8264961094718503436332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 828747553519894548) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 8560181045397803286550) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782161559) (lf 954868679756505152) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 1135002771931119662) (lf 417835) (lf 417835)) (node (lf 123709622493337) (lf 936857582399258694) (lf 123709622493337) (lf 123709622493337)) (node (lf 8389566573) (lf 129757942218856) (lf 8389566573) (lf 8389566573))) (node (node (lf 3691372583) (lf 810731499300306968) (lf 3691372583) (lf 3691372583)) (node (lf 97926090784102505085681668) (lf 8855355989767643299894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843811) (lf 7674728314962298044424) (lf 843811) (lf 843811)) (node (lf 3227943) (lf 891820483057057840) (lf 3227943) (lf 3227943))) (node (node (lf 1062944631225090188) (lf 1008900880973791262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 9298122895628379537484) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 8560027918612425900046) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 8707800060372300988486) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1138821) (lf 3490135) (lf 9002983994349209714758) (lf 1138821)) (node (lf 26941189349391) (lf 1008901980485435422) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 1080980466318344270) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792429613) (lf 6789149494732342476814) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3020005387) (lf 117653516083230) (lf 3020005387) (lf 3020005387)) (node (lf 65424633159703) (lf 7896071249239915102252) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 738675561106538518) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124957392) (lf 9076843001849941131286) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 963870385950048390) (lf 1008913531800387648) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548467) (lf 8855401021365870575662) (lf 1548467) (lf 1548467)) (node (lf 123159866671256) (lf 1062963871671484496) (lf 123159866671256) (lf 123159866671256)) (node (lf 139104597278908) (lf 135255768875116) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 127005875364007) (lf 1008889885857398808) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 8265096208204882935862) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 9076680864566774104072) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 1071964470836232240) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 9003056061838852423768) (lf 2483200005)) (node (lf 1071952929991475342) (lf 918839882200645662) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523156041) (lf 9298239994716249522262) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 127553281785876) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722761) (lf 94568939372588) (lf 9597722761) (lf 9597722761)) (node (lf 135801968320663) (lf 1008900880974069804) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511405016791359471638) (lf 13288824902) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 134706483601589) (lf 107763280150566) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101715094462601) (lf 131954482479176) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 8265006135112823734324) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 7305586267904576503816) (lf 1728667) (lf 1728667)) (node (lf 7584096321) (lf 1098968476816900132) (lf 7584096321) (lf 7584096321))) (node (node (lf 7046750217) (lf 7084360455804573614104) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453701) (lf 7896125303430559924288) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 9003074032256896827400) (lf 6778560549) (lf 6778560549)) (node (lf 3473719) (lf 1062977062656868400) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 7717969971) (lf 1135019264605519902) (lf 7717969971) (lf 7717969971)) (node (lf 7718215763) (lf 1107970729612066824) (lf 7718215763) (lf 7718215763)) (node (lf 16040943791) (lf 8707800032884510294036) (lf 16040943791) (lf 16040943791))) (node (node (lf 3556974613) (lf 954858784151855150) (lf 3556974613) (lf 3556974613)) (node (lf 466999) (lf 8855247898978539700270) (lf 466999) (lf 466999)) (node (lf 9076770979996205891734) (lf 1071946881670430756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 108863999754296) (lf 16577781943) (lf 16577781943))) (node (node (lf 156136825651220) (lf 117660831105102) (lf 156136825651220) (lf 156136825651220)) (node (lf 4228309023) (lf 1008905279020580916) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 6789140484234552836104) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 9003056033251550101540) (lf 3244301) (lf 3244301))) (node (node (lf 11611234443) (lf 9298023787849274884120) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 8855446067257749012544) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 828739301008605196) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 8560262128882793775160) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 963853888912908312) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593222676) (lf 8855220876281263800364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632900) (lf 738675560569667598) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194641) (lf 7231862349700968775702) (lf 7584194641) (lf 7584194641))) (node (node (lf 954862087250813060) (lf 954863182198366262) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864792845495992472) (lf 9298023799943902789678) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287332377) (lf 130852286480432) (lf 53332287332377) (lf 53332287332377)) (node (lf 958521) (lf 127556637229126) (lf 958521) (lf 958521))) (node (node (lf 3557138469) (lf 1080981565829988419) (lf 3557138469) (lf 3557138469)) (node (lf 1597507) (lf 7896071254737473241142) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 891787497708060680) (lf 6510288977) (lf 6510288977)) (node (lf 3473693) (lf 8707836071577133973542) (lf 3473693) (lf 3473693))) (node (node (lf 90673421184014633310388236) (lf 7896161310237346398232) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1135024762163740744) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249700) (lf 101164599672846) (lf 15638249700) (lf 15638249700)) (node (lf 3440975) (lf 8707800059272789360708) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 9076843028238220197958) (lf 1138823)) (node (lf 61026184060943) (lf 98960878764062) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132620) (lf 1135024762163740750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 9002839848374808018958) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758472331) (lf 138546787147806) (lf 13758472331) (lf 13758472331)) (node (lf 93696104703966975552176150) (lf 918828887084433452) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 891797948437413910) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 101166076067876) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346069) (lf 1135014321366990912) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 9298239972726016966702) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 1099005862830047336) (lf 778323) (lf 778323)) (node (lf 16510730462) (lf 6789149506826970382372) (lf 16510730462) (lf 16510730462))) (node (node (lf 1035923583015338118) (lf 7527046284777389129752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276495052932) (lf 8855446061760190873654) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 8707754990291166740488) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 1044943972181000240) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 8781713156148537688168) (lf 11074084997)) (node (lf 35737416622125) (lf 1008911876090232862) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434569) (lf 698134917183275016) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368015970476) (lf 738671705970737172) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9530605704) (lf 1008900880973979692) (lf 9530605704) (lf 9530605704)) (node (lf 9076626847213796245654) (lf 8855392013067104190508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415315) (lf 15570526312) (lf 135804250415315) (lf 135804250415315)) (node (lf 134705544077493) (lf 130853024677926) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119307280490633) (lf 112163272900684) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 98961281581108) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 91268592222216) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 8707691955289546227748) (lf 3260675) (lf 3260675))) (node (node (lf 3825508361) (lf 9297969744653746339864) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852103) (lf 954868679756595264) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 90169349013516) (lf 15638241445) (lf 15638241445)) (node (lf 3440955) (lf 1071986461069115440) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 138546787237918) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 738675560435449868) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 91269531746326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840614172431630340) (lf 864790088998453300) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 819750794927980590) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348821) (lf 882796796832153638) (lf 53332287348821) (lf 53332287348821)) (node (lf 974965) (lf 134152767569976) (lf 974965) (lf 974965))) (node (node (lf 1288063580368977934) (lf 131954482479182) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1581247) (lf 8855392017465150701620) (lf 1581247) (lf 1581247)) (node (lf 1135030266232471756) (lf 8707601867903835865096) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326223) (lf 1044926379994775590) (lf 3326223) (lf 3326223))) (node (node (lf 8633859947400709554314) (lf 1080947480969412632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 1080976068271767624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 8560117989505461846028) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 9003056044246666379320) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10268778631) (lf 1080947480969371672) (lf 10268778631) (lf 10268778631)) (node (lf 134702591025317) (lf 7527082324569524437036) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 1044920335231418382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584161841) (lf 9076536757075279380502) (lf 7584161841) (lf 7584161841))) (node (node (lf 47832447000599) (lf 1135007169977540662) (lf 47832447000599) (lf 47832447000599)) (node (lf 516157) (lf 1135002771931070510) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 891820488761327684) (lf 6510288969) (lf 6510288969)) (node (lf 860249) (lf 127557308317776) (lf 860249) (lf 860249))) (node (node (lf 125905692565637) (lf 1080987063388209219) (lf 125905692565637) (lf 125905692565637)) (node (lf 680003) (lf 918834384642572342) (lf 680003) (lf 680003)) (node (lf 1013431976714764496) (lf 1071931485487235080) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408159) (lf 9003056034351061729318) (lf 3408159) (lf 3408159))) (node (node (lf 95119232770189) (lf 8855401009271242670104) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 1080976068271784012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 135249460641806) (lf 16040960235) (lf 16040960235)) (node (lf 3178833) (lf 8707836088069808390212) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 8707908152260916215888) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 1135006070465789982) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 8265105231896812109908) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091621) (lf 82473304375316) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891447050372) (lf 810742501865848876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091735) (lf 1080958476085690412) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254343) (lf 11007123492) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 118758262374436) (lf 2007157) (lf 2007157))) (node (node (lf 48929945329673) (lf 5235081283) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 819754093462863924) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 8559919828922833928200) (lf 1827037) (lf 1827037)) (node (lf 135255903944894) (lf 8560036937906308562980) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 3825524773) (lf 9297933715856727310360) (lf 3825524773) (lf 3825524773)) (node (lf 98531217785703672605851654) (lf 105558351347776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 8560226073697495678984) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 1044949469739221040) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446959) (lf 116553870278686) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716465226540220488) (lf 738675560167014408) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856700463) (lf 1044916484390125588) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13959790728) (lf 1135001672419401772) (lf 13959790728) (lf 13959790728)) (node (lf 35737953558581) (lf 9298122878036193493036) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 747687708499165220) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 13288128560) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 972861642219094152) (lf 1008918473160097859) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091061) (lf 1080962874132201524) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 108860778528776) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 9002893903664964468772) (lf 3482023) (lf 3482023))) (node (node (lf 7046897713) (lf 9297978751853001097240) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964745) (lf 1135012667535769664) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 114358605185036) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 8707746009480191049784) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 810731500307120152) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579221) (lf 1080981565829988382) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 882790748511567884) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 108861718052886) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516071190661) (lf 1008905279020490804) (lf 99516071190661) (lf 99516071190661)) (node (lf 532537) (lf 9297978763947629002798) (lf 532537) (lf 532537)) (node (lf 53332287348809) (lf 1071947981182058534) (lf 53332287348809) (lf 53332287348809)) (node (lf 974953) (lf 118760409858116) (lf 974953) (lf 974953))) (node (node (lf 10551960982613777367054) (lf 963886881576763476) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 9298122882434240004148) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 7231871349203642138632) (lf 6510338079) (lf 6510338079)) (node (lf 3408153) (lf 8781478932684030279718) (lf 3408153) (lf 3408153))) (node (node (lf 24741897609229) (lf 8265060162915189489688) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 131948912164936) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 8560262104693537964044) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375437) (lf 7674737355146901635140) (lf 3375437) (lf 3375437)))) (node (node (node (lf 5033271307) (lf 105557613084702) (lf 5033271307) (lf 5033271307)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 738675560972320788) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107241) (lf 7674728322658879438870) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879251) (lf 918841539252813888) (lf 118207768879251) (lf 118207768879251)) (node (lf 516147) (lf 963865983540903982) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 1044942876092203076) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024123) (lf 130856380121176) (lf 1024123) (lf 1024123))) (node (node (lf 1026919682161262724) (lf 1135039055815114819) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 1135007169977581622) (lf 1728707) (lf 1728707)) (node (lf 123709958062288) (lf 7674674271766769500168) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522847) (lf 1044936275599491120) (lf 3522847) (lf 3522847))) (node (node (lf 130303739076749) (lf 810742494416699422) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 9298113888429124780108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 7231862345302922264590) (lf 16040943787) (lf 16040943787)) (node (lf 3391829) (lf 9003056050843736145988) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 872488965) (lf 3162467) (lf 8781713142954398154832) (lf 872488965)) (node (lf 131403384971407) (lf 1008906378532012062) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 9298167936022699835476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 101165002326036) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105864873598982) (lf 107213927022636) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 100617327796375) (lf 7896125292435443646508) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 12349300792) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852433461) (lf 134151425392676) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330573028832560988180) (lf 117660831105096) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575917) (lf 7527136372163099492404) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 8707502788712033533960) (lf 1827027) (lf 1827027)) (node (lf 8389533761) (lf 891802890870849572) (lf 8389533761) (lf 8389533761))) (node (node (lf 3288653833) (lf 8264925054926368129048) (lf 3288653833) (lf 3288653833)) (node (lf 117661100425350) (lf 1080969471201968192) (lf 117661100425350) (lf 117661100425350)) (node (lf 7315693637) (lf 8560262102494514708488) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 1044953867785797680) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583834161) (lf 112155421147166) (lf 7583834161) (lf 7583834161)) (node (lf 15101206733) (lf 882790748243132424) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090799) (lf 7674674278363839266836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 878307492130979886) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 7084360467899201519662) (lf 4362543159) (lf 4362543159)) (node (lf 135804653068487) (lf 882795697320525860) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 15838576688) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269907) (lf 1135019264605519939) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 8265060178308352278580) (lf 4362592311) (lf 4362592311)) (node (lf 761933) (lf 129751499767816) (lf 761933) (lf 761933)) (node (lf 3211529) (lf 8560262117887677497380) (lf 3211529) (lf 3211529))) (node (node (lf 10920940896786848202760) (lf 7822284261949826400280) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 44535120437257) (lf 9298113881832055013440) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 135249326424076) (lf 7449927751) (lf 7449927751)) (node (lf 3178821) (lf 9002902921859335503928) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 918817891968114712) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 1135039055815114782) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 1062934733606715404) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856716849) (lf 129752439291926) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810731505810817156) (lf 864791188510081078) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107974297) (lf 7822284274044454305838) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106505241) (lf 108862053597232) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986815033) (lf 134153572876356) (lf 7986815033) (lf 7986815033))) (node (node (lf 1368227) (lf 1135023662652096579) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 864791188845625398) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321431) (lf 8707610875103090622472) (lf 15101321431) (lf 15101321431)) (node (lf 3522841) (lf 9002893904764476096550) (lf 3522841) (lf 3522841))) (node (node (lf 59926672416781) (lf 963853888912998424) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 1080980466318344264) (lf 1679437) (lf 1679437)) (node (lf 860233) (lf 6051207674188580175886) (lf 860233) (lf 860233)) (node (lf 3490125) (lf 9002902928456405270596) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13624270987) (lf 112163272884254) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 8855256905078282829868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 891797948303196180) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587536) (lf 8560226081394077073430) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 819738705199775878) (lf 954870336271843392) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1007667) (lf 8265096203806836424750) (lf 1007667) (lf 1007667)) (node (lf 123159866687700) (lf 972886381565771846) (lf 123159866687700) (lf 123159866687700)) (node (lf 114852565098911132447113276) (lf 130857453863016) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724199943) (lf 864774695634059288) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 9298077847537477845046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 7969876220142187741192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375401) (lf 936856480001851440) (lf 3375401) (lf 3375401))) (node (node (lf 1062952877763674252) (lf 1080958476085461022) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871693) (lf 8855446073854818779212) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478765) (lf 8781388847497343172622) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359063) (lf 9002947965552190685254) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p29263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c843511980c64462865c353219541e60339078a13b0dc484e5163809e014c6f8440388060e328b0c313061e0aaa8afc2e9065e0baa100c449098107f60fe83090401457602d915b8b9a425a8acc373096e0ac28abc5ef0c5110162d98404a0970d44825515580b24492149c2930631454e01883a2a10f057c1539086a2a3057c14d85d3031944960af9124a207174488147f7908e1fda82bd05706b51216033907a88f3121423c438186d20e028a7c3370631064e031815f054e064a83ac15f20e9200e28a8803107e203a83ac29920e9453603083a4a2970cbc1b051258ba6449225fc12d228912f625f84bc90571524246477d8b8e0e861b9805b0741060e2e3837300ce0e8204fc20b0b82056c1b5841d229620ac418883b0f6a1f343be874f0732060c078809ea29710742f686550c7144b60ef859f07d644b28a4c0150149451e0979145805a01ca8a1c543228315842ba47ab90a21eac181513f869e0d8289ec6cd0b0a179a89dc5a90bde19dc31651398b7e10741cb51378b26192a89ac15f20e9124e0928072891f123c28c8492871f0dc41c75133872e02743a687cca263160c325512f8bc6166c0e6863f0451210618482228f7f0c1c1ae47538b9244a2079c02908c202e41c080f30f7e21043a9440586e21012896c5ed0c15101e2c785910035101601b840687fb10141fe852a897b12f429542a58b92179a150c2a1054a0c62203c407071944ae29085748323057c0c851298b5a179a893c5ef0c59449614d8190a24717bc32551218cee170c325511f810a02da88ec6770c95446e3b1876ea2331724856511786e216b41c751158f821f2a889c6cd0b960fda25ac521081112c625a84b10a55436e2c986b089930dcc86d44c7898e147c264511180ce4222887c68f0b6e166a886c5b708fa437240fc371103d0e8e094805700e50ac62e8805b07450abe157830d0561442e2d585e68e9b20ec3a651098012001407f5107800a04021cec373073909fe03083a084f709fc183827aa20b150c2af8570a0eb019c83a5103896e0e72880c5ad0bc143fe28b811b86a61c4a082c1051c3e045c7654105822a046c7124103820a004408146b982ba00d40b846b585b60b5c4d340bb8176037a319c6b90b0a1ad2317c6330b0618ba87ec84b0f0f20dc3c350fb8d3a1a7c5df50f98386086a87bc5bb02f111e623c852aa1eb1a3c35950f38d1e16dc35950f186a20aa2877c0bb020143b634786b69f373e647cd864f1f2d064e2e981928af30c2418783608aef15e428b85768f4b20fc3d250eb88961a52874c161038e006a816c34d06b93f562e0839786d60e5a7e5cfd50dd61ba47e54fd59faa1bcc81646d38daa1b4c7e350e782be173c2cd40bf817e12c422a50e5861614aa871c055016543863e487eea1bf071411147f9907e1fe286ec37121b700c41c7483d8bbe273a39ac73510790dfe1b4837e8f9321043e450d9a1b2436c75681951d31436e0d681a11d1543667468ebd03363a8a86bc0c91c4143562e185e0a1a732d465586dd195d16761b4859d077a0dfa868c6910a55433e3568706a19b02ec07050cb8ac61b2438950c98e220a6c11550c7868e03ac0a950c58692026c0aa50c38d521a8c2cd450b869e158438985cb0666151c38485ef01cd0fde2b090c087e30fc428583f6a1830d3c38a50bf894a42f68378770a17727c485cc71913e542de2a6870881cf1c1c384868f0b62166a071c0e30012039a1b2c15d005e16e4137817686c70d9418283628e5b00ec1c5472b80061cb439550b58bea0f723acc83f0eb142ce1aa8716a16316b41c450af8b5e1792856c15f05320642241c3530e2111de23b84830a5542ae1288318a153152420750a786e6171c1d150a584920aaa1cfc373073d428e1b8815d007a006a850c4490a55427e0e281f8905321044144c7198e214aa84ec5bb007a0e323e2c8150f89426e34786cc873f12e41cf477b8b8e425a399c7330ef5020e0a08082a1330dcc1cf509786e60e8284ac5d5044942261b99088a127155c2ae8aa6a1030054083476da1021db2848c421211f1cdc3b9508d8b6a18b2845c5d30e2d42262ea83a0a10f174c0c8508582be064a841c0bb01fd1f8e3f1908190a2205a06cc0d301b2006a83fc1c5045141f62a4848a874b0dcc1d2507b86e617541d2507982be17540c947478f8620ec3a3507786660d82416c8510fc51d4641687508f3f1a3c358473b8e761e7a3e0c8430f8141d62ea8190a0e7205c3ffc8510ffd1fa63b188188e6f1cdc3f44783908e1e0a838d06d0955201e40e8806a0df1cd4401506d900e20743d4506b8a9a1042834c799107e1d92833c5dd02ce3c8a832c799107e2122831c1c5044941862e285e08bd713b45ef45e98bd216042f5505f8e72213241ac737106941761719036a0b705840b18318a0b307140ff50578f721d8e42387628f2f211c3cb505586ea0ddc2955053848a0992828c4d3088a11aa827c445094941361349048a0970924824c1c5066a0c62823c541028d411616c82cf13511cf639e87ff0949410e122828ca083036c09e481f8b6e0e3a3c8c73b0f211ca6394881f0afd1e3641b878c8f1721443c5503f88921232422c847108940f63db903b90a21db23bac81d0ee940e604281fea06f0cbc1ae4769866a07ea39cc7390ed140d62fd83170a55) (ReplayFast.packedGroup 6 0x46262ef8a96a30f1cdc21051858b5e05ca8c1caa901122fba6edc0890c12376a8c0c17302e21604002818ea1df43bc04d85df17ad43be2ef8aec86bb0d2c1ae4125824a43ba8bfc5af22fb00bc0ba514f8d6e1ac4124914ea2f7438418c484380be210a8a4c05d2292041a8bcc5610e2545de030915aa2eb19ec2f25173806a02da1c0c46507011d4602f8750a2e3163489b507b8b7641ea8b7c67b22013c4601c8f1081cb00cc072516d8b7600f46ef50ad80c642b2139c0390b7209cc0bb516b93c610a44f851699002128288ac03707150e462dd803d0721443603d90b4a1c317dc0e750c98b26160c35b507b807a0e3a259c4b3095a14aa795c47f0e593ca62d684029e3f00f46f044878076121a201c03708053c4e3ee880a9e2316bc74fc26d02ed3a761eb85fa9cdf09241564e6d8b8e09fa735c5470e1139a62d785e69ccf171c2f34e658baa063a152c5af05490e8e01783a29cc716e40bb4e4d84920d441564e038a2e1312700c33520b137f606d903e9bf703dc0604df980ae049c0394df7805e01646f04df58b5e05d26f0c5c90b5e377e0c8818f02ee412c0ba4ddd8b7605da5e9c30f03fd28d62dd8174908f00bc0b844138f460a32206c40d0a36104a1bec02906f9210e11085cf21091d46110875086bb0b841ae47ef87be18a22bdc02507ce15ea3e4c1eb0f5b1e1c3d6457b886e1fc43f787c10f9215ea41cc24904e920762e9818e902b09448754813839a166a3e1d11522711d1e2c586288c7713cc26c89ee85071f0c14145a38b3e01d401281df01161d1c1bf459d8b863c4a1bec46106f910e61a983188733151c38140f38a8a1022028c05100b203cc40942b1845a3c7a06ac0d501810a0e012859c80a3378415880f3107201447268e95082e0a0c4e443818b460e02158d0d9221e3a4a141cbd301da28d2028c0f31d2a0a0c0288df100b241ec31d8df680a320e41418ddf102a03cc74a80510562443c6fc8df70b8216b441f83df04ba14142f491291c06159432685c3093e20441cc90e108710ac64238dfd10860ac48868e030da23802141c0f305060164409d0c900e518ee0188072850703cc40e912d102a20e474a85050aca204c1d3863b01660a0c6ee8f10850702cc74a82831d1a44a420285c31d36013474e4ddd8bd244a42028b178b861a1241fc031106f16b41c6463b882e17a43268e671cc600c42d691290b820e342e183df1cd610e410987ef105218ea409d12d1d251fce02c807284bb17142f340f39bc21fcc099812f225a03cc74a88131d26105c41b85c9221609ec70d8e9f165e09747474837906e3a3a409c1331d1e204c74c47f39bc220e4079912d1d26393474b87f31d29204e0db8e8c81e73a54079912d05073a441d38e9281e720e474a80f31bbe204c4238df9075e37ec0978133221a1d4c6ee8df51c0209ec6f8825d05063cac4088b169027016c853883e81e702cc1b8802b1d2a44b4732812f025a03cc79485ad071e0e34069806f011e204c0af801a9ccb44b441c8e95102a04cc886827b103a16b43a98e651d26386c7478e8b1d3e105c141825d162f2c5c15785c5225139967328e6d0daa179c2e28e6e903b3a54896881c902b44b440a8e94901f203c7968f0f03423c72733ce69074e399a3f9c41709322f4a3e1c7f30f85459e3bb8514890f121c40f512d80b64262887c05b214d3cae2e191289e533ca41d78f2a907f37f441f8133221a37d43758e009983330429548399072432601580b28af70dfc2bd83969e2716a46ffc6770bc937de6fc83a71bed20e602b883900e6049c747443b88763f52428c5cd0749211e6fe83b11bf1210e6fe83bd1bed10ee870843a907f37ec1e38dfc90730e8c41c8e94907716a42f0483980ae426474b8de1102a3a4c20b8bd3092e3a8484388379d160674746459d87ce1672410c5b30719207674c83b11d25205674b83af1d25204e40983af1e42067478a48139e3e06747894811882e10546ff40f381e63ce41d88f3e901f203c791819d1e2d203e0d281b71e191d462e7818e80071d4400140f3878e0ebc79d409f821e03ca026c04d013d1fee1a990c888070dc420147bd8caa44b237fc371221d1b4e36886d28a17142c1fb41698dee1bfa0acc15902d10df61b4837c87070da41c1439986d60e623bbc7bd0eed1dae3de876a8ebf1ef43af47eb903a1fea3efc81d0fd51ed640e87de8ebb20743ae47938f6a1e4a3a7c7b50e9d1d063da87408e63205439847cf902a1f3a3a4c8150e911f7641b87dc8fab20dc3ea4799907e1e623d8c8470f611cbe423872e8fb3211c3ec47b390a21eca3d0c8510f411fce41d87f28e8b210c3a2468d90721a322bfc8210afd14564098514901b203c28a480b902214523d9c80b0a291ec6406851486071ecc18147af8f5e0c0a3d6c7b106051cbe3d6830280071cbc00147318e62000a8b2c5cd073944e60279138a20b13dc88242b186e60ac213fc37304fd43de0ae90f6817f0ddc05f4fd580a63f5285ac375216943162ae90c48e5b0dc4396439f80ca0e7a858c371216142be2e490ae818304fc06041cf82c2073a0c7c15f031d06360af818c87bb0dd41ee417982ba05e20bbc15d02ed05ce0ae817282eb05740ba418b82be062a1c5c37107150e461b8839088ab0ddc22a417182ba05c21c6c37107190e261b88388a10f)) (q (ReplayFast.packedGroup 6 0x4fc0a088951126006a8b6c1dd189d05460768150a19f152c19b90ce8bab1754033916ca51b09bc0b9528b81120522944c643212d4a1e30786190b354a162148531011205248cd9276a50716cc2d884888f771e943dd52818bea14aa93fc535230549f626384cb0892141a93dc1cb045149e61b88375081149de2989210a4eb185c306859aa4e71a94355859a85e716342c086b683db1cdc40241e783da0bcc0f352719fca365c1d68ffaa24f19e4893526f874e0efc6ba52678be20f728cac44509aa11aa7a2c53d232a484a78cc31f045e499a6a7cd4f1e8a069c78c526d80c2132a935c5b902f149a62b18712845710a45cb422784560c3c1135267838607a28cec3d52339499630e8408a4c711143d952618c8a496a91fc6c9247d497e35d8712a4bb110c92c525b86aa1c5292cc5472281495e38e8beaa4ab1a7434f8be0a4a709148f252518f421e52927c2e106c549362e9818ca4971a84132524988a20302923c33306b949161998708a487017c0c55241811207a291fc0fd055948f621f8576a4771e6413152398eca1e643c85237869e0d7a91ac56321811e46191816705a6099a211c21b0f22108a919c34d20b948c6194918b0d421dac4279212a0cf08ec833522f865e20f2916c09b23c948ae3d5878103c9488e911821aa453018c0c552278b6a05ca912c72f0f460a22911c7750f1d48860be8214a43f0ad41b15065a0ca098a82fd21320be052a90ec43d243715148a043f18a860fc290cc245057a098a90bc333227d48560e1823103d1484e304853d02d148461ea83f2a41f1584906c4430ae91cc60c290f08aff1cc42bf520b8d861b1c904c61b0c22166a903c071016d3f36140817d058e3d548ef8fcca40b0cc41b0520385c60d8a8ecc547067215841a987090e261c5430a91d8a3530ce48d45201887e15142b851fb812247ea8ffc1c506aa08a28e4c547239147f62e485e0a3f7023400d51f98a42103a8fbc5b3071d47d613291f38e761ff28f8c73f00d947be1ea83eca3db2e8438c857723d7110c5cf51e98a8613f48e451e78e362e828f2c3470ab603c435f8157051a478e3d28770a3c316dc1c651df8b9e06328eec64506aa08948edc05f045147662e580e6a3af2e7c38c8ba0a3ab059487751d38ac215c28e8c44d0181473e0cc8f4ea39b06140518222a397157c2b951c98ac215ca8e3c76b0ff947162218576a387157404d8156a38316d40bb51bf866220f28dec449098546ee0ff81fb0e0a024473151b982fa0a2a8dbc57707a7110c1e951b58abe13ec2b951b380de02928d8c3d5084546be06d8278a35b017c00d51ab8d361a7459847a78f1a1e9a8d4c547234f187c38451a58c4202540ff51a3a11e108a8d0c3331079467e2e8839c87a70f4c8ccc331227d464e2ae80f1072a42440ab5183818e051a89bd11b028d444e13e831303f543be04281fc9a270fdc2a183f117df0d3c2b087132226172c89b43d387a62f3e197913e87a710fc1e9854706661c1c38485b10c5a16542cb850a90971fe4233483d869a0d822f5c4750a55112e1ca84a883d709640f543f18abe2f3a1e9c83d087e18bc2f58425069e1584389884b17ae2fbc8c18b49182a18241f88c070a8615cc27b90ef0d3a444c1e9868f0896344c29543f186f6462c8cd83f0a3170c8c29b80891a2f03340a5484b8ac220f42f5843f10962df45a08c03048a0ca42a082bd0dee1a7468b879d0f321ce442481692316052c0ec87af068e29128c5c0c7019a27648c4cbf51ba713f42a185729a2f0ca40b38262909720f42f5842507aa374c1918d17172614f4304884a9ba70f545ae8dcf8a7e0ca4044860907e637163f0876b0291345e1ea883d084a0af4877808917d60d3c2b0871307ee172c41e85eb087e17a40b385df2316373c6e282e902e605c484e8585000a00bc6e99113212e345c1e183ad09f6400a877c6090a7a0c8c425c69d02d2212c3ee808907e52f3e27b8572907b17a441e4aa98b92063241ec5eb107a0d8a3c8c7910fd920f61a782e9231229d455e869d15522a5c45a83f70ac21c4c2e5883d09f6440c55a909b072a403241eca75157a1a742b985430c662abc27490268bd710fc1a585e9206e17ac266836106c60c6c1988333056a0b8441e8bcf15462a5c53a806b0a7e031c8c94bcf887e20f487791990dc62f3a8cec3f323371f743b34bcf8bbe2cdc0b3853f018e2f3a8ccc43f0c5e3bf475e81df03ba36ec8c5c6b91d3143be5a08c03018e150434e8167179f099c83481468bd72f3c2f4843f0bd540c62e883a0907b18bc4d689d913ea20f44ca869d02ce18248188f451c2716e40b945eb86960d841b1830906620ccc17085610ae6150c2f591990c5e466c87f829b04463bd48c4918b21de1824709519b948a28ec4ff85df0c12408a8cccbeb0bbe3bd28cbc3dd0a55465642587dd07e5464e09181471a471d8c3ab4bcf8bd210fc05480ab1a462f3a8c8c03b104117ae2f589cf09d227aa2f5c4f50bd540de1a58ddb85ba40da691c34b06c20d8c18d832f06620ccc15a82e10c5e14fc6ed8d23166e2a5c5f5869d018e059c044814b20d2099a6edc99513ea20f46ed4d2380d6177c69e4bcf815617a41a5843f179e0d841b1832f06620b845a08aa313b2462c0b380c700d63534691918f807205c28c6c0e90d760ab28c5c5df179d) (ReplayFast.packedGroup 6 0x173c2da88a3048200342cd4c4b985a32bc005830b062e07e42da867921a930fe61f83ad21aa340261fd0d519ed30be18b83110282029484a827e985b326c0dc8c3494c316cc5304c2b88fa0e2254fc4f9074929c62c9863094c3100489349fb8bde439a4c7c13f09720402455c16b03f1011e0248047008a337c66590751915229e0dd81b319b63a7c65c48a188020e3243accb90336332a417c3e7114d208e00585a90bc2148c18886770e29101e09f8141080d1cce18b83110282170c2e4822501491a0e33e85e88b47162c318440f8b52088633e85e080ef16e4946400b9936002c658401d80ea022a005c00b06160c5c0ff840f00ee30d41108031194614742948031082200b401781df0b3e0fac00e8c770b4632043358aa3151e06541d38c7918fe173c944818e8b470fac28e85290822456c5478c7f0756320c2d0c67b0bd1116e65383ab195d007622d8a8f005e0074038898f018e03241c187c70e66177c0ac8cc288b700c4017802d08b6170c885445b8616147418a852704fa124453780cd153908866178031005e00b44558c4f035a31742e1910b1896313c62b830b0a3a0c542938c6304fa1244530400b88b601dc11081b918ba170c62e840f00160034185831703fe0c440cf81ab036a31446278683031e16bc2d0422190e608840cf8c5088b701dc20785a31046116c0dc8c6f10e608840cf8cd288b706e422d8cf7007a209e0d58cc288b70eb422d4823a2b606e4680479380d202da394c5c322dd168e2d180691a16077c207830b062e07fc294813f0a3a149c0a090a3007216bc20881b50e524a34248819f199e31e466c83eb08ca2a72394c19f1999168e03b85a30282088405245a380d202ba2d0c593225d116e1f585a284830c542939125105d01de207800b001a0c2c18b81ff0a52148c188851d062a149c81a85a1044a09040d581b9036a1a0c03b8cc71a1a116c6764683862a149c6278c5d18aa116e2d785c9224a21d203bc51d0a52103c2918527206a0c5c18885a1044a09040d581b9036a116c2088229003a002c006830b03fe1a0c657807707d639b467740778b9201dc65f8cef0d1716bc733407783be27ec32a859f0f7a209441387490f8a1e4c1c18077212e30b2341c68319ee167c3de83eb075a0dfe41287c506fd1a0e2df836b03be17b42e48683197633a42d7859f0f7a0fac2cd882311421a2c39446838b920c542939119224a1a0c2d788758b3620be94686948d07148c1c98527099632fc6438cc907d6127c54f445b8016003418a8527007a330c22d8cba84830c5c18885a1044a147429185290a4e40d4207800b001a0c54341824106f220bc0d681a9188630f422dc5c90b5a44942cd910b0d2909063418c2f03be30ac185831703fe103c18885a1045232cc32a801d0a5214742088c3f0b3e1ef41f58825104e27ec3a487c50f260e0c03bc53b0132080c0458241153601dc1a183210aba05543b787630f62116c0a3468386160c5c0ff840f062216841148cb30caa14a428e8031005e104445580ab10ea2a6c55186830ef632a420a8ca694c3119412f8a70905f20bc01e8031186d20be61f802f197d1f3e3e7882e8b431684305c141014a02ba2d0cc690b42313c0d6819518ba331462845a18a3a14a4207803108220c2c18b81ff18d2335445580310b4232fc1f58a61041a31c465b45a1806206b40ca85a107d633dc6628cce8b4306542d0802d0caa17b400e860b104e1ccc0388c7102b2263c0638c7899ab331c0d6819519ae3434662c5c9031d31a628e8529028204fc8518411081e00bc185831703fe31a4617819f18a2063c2e481b918b931a60a081df18d20fac5308c71014a2252638c5230622422c0c74c69987e067c667818f0b9206e467b440f881e317e29183110e2922ae455916d18bd22ae0ed81df1989225644a820f0416335a44ac5290a4614742938c69041a31c2439c1410149103e185831703fe14a409f851d028221cc6728c53115632e444a840f08220dc400d815f199616442c4819b22ea338a44accb903c204fc0a0889507d633741b8801b0b120e32455c30b062e07fc451c13f0282228a439ccd506160c5c0ff813f028221cc0ee81df1146313a453c3a7122521ce66a830b062e07fc67c8529027e14740a08d03082221cc44a88750156342c451c17502ba161c00d4895827e050445188a5003521d643a83e907ca315a43acc5b07d633ca439c317027e0c440a08223112a21d400d88a710e64a3c45148759156229443a928f813631b41f58c489a17342c0ca81ab1871342e65b819f186d341e68381ad034232da683ccc3032a334a681c30b062e07fc0a0813f06e2006c2c48cf90a5214741c6840f1a0616442c481ad032a45d46694d03828204fc8518c9699ab0c2c18b81ff19f204fc0a08cd51a06006c0ae8d069a070c2c18b81ff19f233546818d07832a3312681c58702e933e6294813f0a3a05040af801b06e2161c208928f18be33e40ba8cc499f30dc467c85870b9e076c45283e71a0e340c8ba8d0a9a070dcc681837119f20eac44f528f8a3a14a41b88411251e0774452929325224a560d68c5ca5231474294837108220774452929318ae0f949488c5aa52707741b883eb07d233cc0d68cf7252319ec33488b4a51f161c1b8928f03be22941f58175197d4a3e0ba8c4e912b))) (q (q (ReplayFast.packedGroup 6 0x1c4219ec55d0e261c3c19e863523460552148c5b113f50a3e14882f7051d132e2da81f502e9101e68d81951a310e5e6f98e050332347218ac4f509e613845f14047827e05040234287800a425a067c05d0149011e0ae803500350106200909c804332c400fc5c1019e0a1c18a81f70016019c2e080cf062a16d40fb800b000a05d40e8873302ee09bc136828700be018c02083170a460c442938047037234046418c5d192231bc010810b072e007c2bd82291a1a132c688820f11850e5e03a8d010b6a0c2c28e841d082e343468285ef0cf21c1c31483df0802022c61f874523e1011e2e080cf050e0c540fb800b00be16d4002817503a21ccc0bb826f04da018c020830b0a3a204466f8c6b008e31ec6298c8b00ea107420b80210216339c670806d0bde19e439f87450e0e1fbc0454315862a338c0d98cb8862b06e441340cf8b82101c0678c3b188607dc0d68c36803f17bc2e083150a4e0a1c2e78733215a011c0dc81ab1a0231bc6488cc306d601242da81f7001631740098005003e01d4873817702ea09b413781d119061a5405c9151040602743a5874d0e8a1cac3e6801d0afa22741ef909d19ed011e2e087331022322c66f8ce3008e06cc2de8cb9072e16d40fb87d10016314c3a08005003e01b4453810b18f51cce39981bb0372336a399cc5519c507de01a81f68b83148c188859d0e2915ee18b831122a2476c89241f78b6a07dc0ba44078af6326402c84071936002c2e087328af7101c64f819d1935101e43a813314c6101c892889321a5101e53188750af616a412e8071080e20ec33b88c494c701bc43a48c58622148c38b4875862e0c4428e852710ea298c02a805900b6015c1118c891916319464781a1032a082c6488c870b3a45fc7888365192623146398c9509221074646846515e9298e00588a3805601ca2e0c1f70b8121d643a80050056002a21bc13f028210da43ac8a301d20c2c188831500e6016443a85a904ba0acc1b082ea9187127c57b48759a0e21d467148a3914616d44618174922b172c32548c5907e18842f448c383ee438c00548a3815a002c02c86830af522862db8c2a913b0eb41cb4897827e05040af80670035225621280b4905f13ec1ce4823800a0292408cce30772337a305c0671cc915ee64d8caf03423262143c287199606e46694287833e069c67140cf8016001418b830b0af630c402f8287019e07fc3058c3a819f0a1c005857b1862018402f805d0b5230e461d8317062216746228225041a09740674287801615ec618805f187230ec0d08c42819f30cc61c8c410a460c4418a8527188e0acc265849f050e2b42001c003019d182e6fa8d0a87c70f8c3d9457b813202ba141c57b05060eac1e08cfe8af733bc67b83b519e90a0e1418d00886f161c2c4801a848316cc01888a08017002c64d857b0482182c0178437193606b464b460b886e326c0a0813f0036161c12081a1035a06dc0398407192e326464f817705be064222dc45b194515ee0ae815f1a0d10de0058cae85070ea4684400b85061a0c00542838af60a0c3a880b2850732a464d82410af62044141815f0c16002c09f8141086e16d40178177080e006c0c890371046328c1f38c4c90470dcc294851d081623dc11f8822886f326c120857b10220a0c0af860b062e0c2c0fc90890a5214742058437153620bc1f38896905f33dc0d68cbe886f10dc41783e7151e0e9c1de8d00905f33bc20a8cfa850707442e082831129170601788a28507057c305882f05060ef462e81db19850a0e0af828321121702141c60b105e0a0c44bd295189d0a0e0ed83e71986331c1418c62912b316c0ed8e94905f20bc62b48938b921fc2411cca9189a329c6598ca3000310541f38000902315ec2e488228fe316a42f34733992e06a464f45c18a52148c28e852718b2076c66045978bde44822bdcc9b0b2e15ec68385290a461474293877b0b81182e09f814106e200c400d45c199a2065466045978af6326c4628311062e182c11185290fe20c2c2bd81f91952090464d800b0a3a165c408840b0e660f9c6168cb722c6319c2e0841700ea082c899481186220c5c1118597027e0504018801b113a24540ed841718cd165e09f8141074e1ccc01884070036165c44b911d112a224c46181db10211cce65f8c6d199e076c20b820b14c5182e2bd8c9b0c161ccc683489786160c541d883af23ee330c684847d08fe076c6878c8304fa097c44b4733801616a43998dfe8c170c5c188860a918b31440ca8c4e918316cc439c03107191fc63f8830b062e15ec0fc800b0a5214741b8840b19360c4443988c1044920be0ed8cbe8fe30c2c18b857b03f2002c294851d06e2102c6548c9b0622088c3f8882f112a230689d8d06905f230446283e7082e31b23f8cc511892105c10588c48af732a40a0813f214614a428e840b02ba0904017801b0af6326c0058c4d028204fc0ae802f0036101c85185b5105e333c0d085e719ed15ee1b98ca6886f318462c4001874e009421b857b0fe200043a2808a98c310546304c638cbe105421b4241848202da616c1db151d09066168241195d31560da8cea8c17089443942418482002c33e85a9062e0c4430591fd0449312e65183ad194d09060058679048216a486a42418016312c6168c9b188617bc0cf81ab036a334c6618ceb02be) (ReplayFast.packedGroup 6 0xce418c52a18cae3af294fc71d16b54a760fc85ef0b6a18a294dc3252535193e75f8ec10c9e3af294dd18324454a6615d828ca52f1a7c60f4c6b89c231aa8b6c325018e478c37c5109938645b40638e530177387c88480baa52b091413152938d3a213a948c2bb04c115f619c857ca51f0dec2385183819a460a946c24f05594a2e30e8702a47703b408f47afa4761eba944c9c30e4627c2661c72314b5321e1a98cc28f5b033434f826484b70b3c1ad425784b6095c3d681e284ab0c8c12a4811a42a321c408504d82f60264111421fa09a1d9203ec319043e01f212ac7610ece1eac3c382fd04aa078a3aec75d0f39074e0e98302a50b07e42da821ca4ef093c18c524b8b5e05da10ec02f02ed086610e82f90431490e2d781fca47f033492547bb8f760d6a911c3250a7603340a34a35868e28d2909c5810d6547e692691df0e2d47c601e8ddca3c71d943cc8260a3b703c42ad828d23c6054a8e7c00f039d46b62d586b2a327464c58c82cb16d1464e15c82bf164d460e8348264909f1504196884f0b79398e0ff81fb006a398a8b7c37706e212228b6ca2f138603ac5b45163866e32ca899c31f03c930ae3238c2aa26300140704c5d866e3174385512fa19a434a890c279007209da88ec3370d5a152c38551038a921044292849098f331e48814ddb86a2376a66cccd909ea13b45ee4cd993d213a44e64c7998f23362881cc7916d143f619f835aa1ef16bc2d5827aa1cb03bc0758a54a1c7164c2c586cc82c305840af8224a1c3158c38b4dc79ef23c740f08dc6a1ab478c14450d384ea411c0ba50bf8452088c851c5cf032130de65b8c36a12b1524850508b9a7a34bc0cd8d2ca1131c744f9407d80fa438283ac4ed182d413e3b8904d8eb2047a49ac9351272006a823c2750b7209e261bcc37179140d619581e91f9743f40b44fc98386381261ec55b09aa30f278cd0cb1845317613b85b518b904763b887590239314662883189cd700b4070457f990e07a20c0c17b055505fe0c0817f0afd329e65381e29ccb070c0f14ca78186329a705c53b019213b42384e058c6e315a6ffc6bf088a134c07884a49beb321c0f14df383623d3a427c76b109d35162d885ab0cfd350e6aa8d4303623572660c63d1981348e28b848a9a3b0b644364d1b8d7e1d36222855b0e99346669181229a1b14ec6864d079a0e3c8c8e78d6c9a0f341c0d381b31e19344629d83211a1b03240a34d0b80aa0164111473181f21cc2135c31304d607ea684c2d705b6270a676c33504d233b2683cd450336354a682c0c92329335e19a816b19ad340e16382db1365340619a86ab0c4a1c12646c17d058e323267fc1b50372067c7aa4cfb833a355a679ccf30ee133e61969046987b11143a64c3b8ac6496a399c733188630ec0db8c3c99ef0eac6c44cf584920aa2679c7590241213e427816899df1b3c0b44ced83e20c62675cea31bca084c7604ce980ae03fa673c17d058e3d22672c31303f1337e0648cde99c7178c86a8ce18b8a1c4266fd1c7232933763d0876099b716c413d4cd98592270a66bc02b03f133568ef924d0e21334e02c881c99a308a411185cf199f01640c84ccd9f463e7c3278fa098b30d5462c4ccb89aa413a664c0eb0519331e38e8b0c99871b2438b4cc18c1e3a7262cc6490c8e316265fc62103f932de38e8cb6997741540734cb78e4630a2659c61d216d32a628c84c2994f059413d416382c6316a651c1c506aa19142bd8c530ba6418a64fc3eb1f65326628b91f8992b072418c4c838f421e2c0be82bf1905324e09f824b209132468658bc0991f382c9218f48991b379c9218ea4991705f47524c899e32321e3c38766990746e417e82149903018c0c74c7f8d6209e263dc55d218d31e616c82c3136531de222867898e70d041a18a0698e31edc637d03b218a3042636c581226131ae077811e98d302142de4c6786260c2418b881298cb27b4078898698c726cc5c580ed143d3186126869498bb09dc13c803902e922b645688b10b3525b64b689710b35316e125801a98b30cd4824905b049a166a62bd0c50692488a62ad03b02a92bde3638af698a70894626822898a30f5c1ec81ce9027416c4098318989f0d0c19f8a1e98930d046244c4d80be0642624c33f15a5311e1268318988b16142c086cc98830c6482d81c90b3530fe0b681fc987340f41ad4c378e322f1a3afc75f101130ce02c818a9863071419a8021209a07e2616c07d039d30ae324859a95ef1b0c2cd4af58e3a2c9a568c55b02a92a6e3238e9c951f19143404a63839217ea51ac0f10ab6054a321c7b50f1118fe31f86430b35263e1a39192904f153441348c586524a12395c5530e55230e1a9923e914f10a493b41518ab6054237cc32523051a3637c868c913b0ca440845bd865a16f2032c065131d1b7e1999236870300a41c0412580ae049231cc32b242517b61b991028b7f107432a85bf041e17b431c46dd9f961b4436f86dd1f91225e1b98896912700f451a4875866639aa41dc03d21ed209e20083f921ca1c22408c53f25151fbe29f905725151f4684e840503f11f3629c80c9065a051a08dc56102351d3685f81528e970c3c18281fa800701d401180028e8b156c07681528e57133c827467987aa14dc28a45c1844a08a403c91ac8b7b15040a4457d8c4e42da2bdc3550c8a)) (q (ReplayFast.packedGroup 6 0x36561b983711fb235fc6c583a71b293f661b983711ff20ecc1df8fd89ff30dcc1b88fe3075a3fe2782c69b1e094dae2a29278a6d30dcc1b893691da60ec476c5369874e0ef47735367819238926bec58f0b0e17821c1c38306e60dc46be4cf7878a33da6bed3671af60ebc6be536787760ea46c4438387860e0a8b7c54922dd4d963b287f908d1253e9b2892f086a253a9b2c429086224f29b1c56120a933ee43e90c711c5068e67d81a287070dcc1b883c9076e3f5a14ac46507050a4e14a8292a6c316042c5862ca6bf016425f4d238892348c8de531f9d2e3aec0d58d3a9ee33dc498f51af8d5a46ba231ce5b0ace3962230c4611cae126c77544618932125c730445f88c2388422f8e2a88c3118c2308edea3c3122c8f0848ca6bb3bd475d81b71d954d660d693588ae3150c2b8535ba6b63af40d88eb2a6b706b40d48ecca6b34d5c0d88f72a6af3f040d48f96912f151c9a545d5807a225c2ea53559126025484e5353884a1a229a8c13300e541ce83985689d3f00e474f51758b8645d29a7c6d11e0d4d362da8688a6970ccc38353498b6e40fa9a3d08b0366069c7454fc986860c74122835b04221eda401c0c9043e34322d2c09b1f91056607590c70576413a013c0270b4a0562249c3352092325432540b980ae00b424940038172000a1bfc803095500961f5802506fe1ef23e7c7cf0b7d4d167dd83a91f654d0e1ca8bb6a6834444111533f872a362a95ed2bd16b135666b283a91acd355e6ac83a91aad4cf6557860917e94cee4ec808913294ce62a48488a263004489851378a820cb489b53378fd215a299ac3330e0940fe2a184f7207d4cce67c911b02a54cc637c911b0e8946be12482df235d4cbe1998cb2a65b0d54388532b872a20b421053299dde3b8c992c5c707393a763098e9ca5a7188c354870aa4ff026c8d14e05813638127e6c325028d3dc699283c507723df26ffc55b1bfd30be8bb8c2e9ed30d1c9694a9b839a2a6a7a9c32524fd170618b80210bfa0c2c0ff416182c2170270ac2031f99027e1b4809e8fdf0ca43f74e0da0b6205a704c277090e09d2109c2131c1238541068e0c84273da41098f4c92af0ca40a444e3801e001404b44d789ae138c4ab4f4b913a29e26fdc0d11bf533ee67d8f53033e35ca67dc1b519f5068e6b28f4b03463dc2993c3430e894c8e99181b903760f147b85323a64606d4992cf83075a3e3a991cfb5075a3ef2990d30f262335fc9888d9ea63f35b46b283ab1acd4c762c083a4a6370cdc3855319861a0c1413b4db787d636da98bc32f205949f62f3825d0b8e49f206ac44d01a93a8e6988ebd034e3a8a97cc24d25f1354e30f911c99ff33fc6a9531586420522987d30f1fda0eb48015313a61e35fc988c3ab1b154c3e1dc83c51fb14c36298852f17493dd67ba8d6b035e3c82985d07b081937ee2288dfaa61342741c4872d0b6e09ea86dc5b121b618c2267c4cf137e136c5dc44cf89ce133c4e053078192047a135c33504d54c1619482390fdd4c0e19b92730e1533fe67f9303034206dc6aa530399fe35740ce8d7894e31614538530189de2e6a97fc4ef17cd4bf644e89f8a5f7024c00d424b84920d4c15440d5849603526fdc24b1bf5168e2c085a2a5cb09b497252f98d4e43aa97bc30d21d517ae941863088f711ec2f54c41866a310264fcc9f1f854bd61a48adaa5e73fe480883b91b29444e19a9112a5e31bdc3d852ef8b660e227a7c24b04f93cb6005852a93cf13cc4f34d638eda054a4f3c4d909ca279a21cc2490871356e09b826d0275350e6ad8f2d1ac6066c0d98d429e5b356c0dd81a51a85358e6a381a71e1d356e6ad8d63032e06bc6a14d639eaa06646bc4d5b9e5a3c5c0d18d4c9a97358c6a5819b0366356a6a5cd4b034e3c526b1cf3f1b3e06647b24d539ac63d247a781bb1aa5358e9778d6d034a358a977c1a703463dda976c4d909ca2ee2975c58d08a94ba612580d101814b9e2d7825c99eb017402f8cf4a5cb4274137848ea5c714cc2988baca0b740ec8634c5ba0b6316c18c52e180b602d21e8c5df07a13abe107820b1d5d3da6107820b1ed1084e1098fa28d6316342c086b0a06b182481a52dd89e64b7296fc4ef09ca2e628dcc34523714b7627289bea5b709e43478c7fa08e31fa96cc55309413d16304832b1e894b5e2cc858f0d994b5688d8a3484230d2410852d38ab603c40ab48118112181440852d186921d1210bc22d0386085a967c167047638ba966c893244e1ae420652cb8a96430c38352c9819a478c91152bb89da047c3aa87570f421d8c14682f11a194a6e34f929a98cb1384076904f0e89084681d87a10f56053c108828898c7319463152ad868e4ab294bc723120d4396872929716b5439634e92ba98cb4394632517b802a093c8bd52718bbe49c2963c5630e294b168768712a58703245a652c182e64362791cf210dde3c8a8edcb4d135613545a94d17868e476a12bc3250a76345a12ac25504ae052a95fc3e902d14af60b38ab8a207463c88152bb8d362d3295cce13244e1c1208ec11d02a54ade0b38e8ca56b091494d52b3863a0992958cd6b1ada0ed46b352af840a0a22956c7710f4a3322955c1c306461cba664c24505763322954c32702d14a9e3cb826484b31e0c397825903c906063b787730e5e1e34121818104294a962a58bbaa547) (ReplayFast.packedGroup 6 0x469a445c131120e25b445a8321001a006400b801303de247c3a789350a7e051c3b0903b1b2a21b4930856311161d144b2496d8686222a3a7c4410a9a1d3a4a5d223238e11aa49cc37b1c41247e098891e91d7070c04d8c5691c70b4c74748d9885648420f7c97102624a5a0bcc45f1c4904c6098836311c6232c0f781790b32161c2c7859512da22d42f182350bba38da0bcc5990b0e163c2ca896d11960064009800d01be04b40bb818f0bc608d4683413186c607bc00c800d02f2037c0988d7c82f305e447181ef11b222d42c78587002600340bb818f11d623fc71c8e35032a38c247fc5870b321acc35b854b0c3e49120bcc36311c607bc0bc48eb86e20ddc34b869d0d3e25d4724895a82f3161c00681791162232c46c88b50b1e0064009818f02ce08b47868e2f02fa037c17088ea91c70d340f78587001a46fc1b18361116205e4184833312ea238c1a685950b1e161c2cc82e118a61c64322896c91c707bc46c88b50032003406f8e1b1c3a076c0ee92928c4f191411441ef91fe0064006920301c207bc16e801311d6256c43684ed116a006444580ff01d6141c70c41efa40621b416d832f116a163c00981ef11d60644719817d205a232a0f7c8b518fa0dc471d832f0b0e00342cc82490696238c8a78c7f04ea434c0f781f10c4e36ac72083eb127123fe4a58f3912ea22d490188ff10d9252e06d894b219e25d24a5c86d116a23fe67c876120760cbc445923712960b742ae90c711d522d645a85df124522d645a8d9500a522d66ca886d116a01ac49148b59fb2365443682db1af2248c621858f0b0e0dcc009800d06e2031c46c88b5120e0b7447581911aba05f4465834d1ee206546a68269209205d245acd95018622d479c88fe923f247c4ba4f3986e20ddc3568e498a9612426cacd95120e39242c785871246179c2ef82d71d993cc67638d3307723b32724cd7d0266163c2c3837306e2248c2f38e118bbe3b6477383ad1a79345e12282bd0d7e345a6cad2171afa0d8c4ba858f0b0e004c006859902660b8c17088d90d6606440bb869d1aa2059c8cc88b09aa33c9c78d819f1aa1189e1ba83710c4e02548354d7d8006248a48fc71d120d23fe38e897491c7092416e8278913f244c044889e916b256c064886c914b20b43b0487d8e42242a42ec42911f520c600188f28e9f0dd41b8926484db471413645e59226249c2ca8587125618a43008cb126c509b66be826c8707151c8e9426da38a09b48e48003124e23cc38f892a84db09b41b1436786ce24f430488b486cf180430188a484db09b42bb4283835a06547b2426d8b1e161c009800d04da0b8c170817703224362136c05307a6000c2c7858706e6004c006826d02ee436498f90ad224a1184263891e84db21f442e8019002640dc47180ff01d6177472e405380260034039400380a609b4001838306c5000e0018367076a0ea41b88ed880a7014c001828300a6000c2f2854309d223fa2f2c05306ce15cc2af8d9512050d9e7ec800306e20dcc1b386ef1fb5135e1a690de86cf000c1e08366850713bc483426d80060dcc7ec826d07520f041dd8ffa813b01d4418874f0139014e001837306e2014c141838308ca0ea476383591d6d119676283591d690a0e232828287070e0c00984bf001a37e4001858f0b0e0dcc1b885e522160974221848f098e135a232c3c107520d9e1b98ee685070dcc1b88ed9076a3b4a029c00300a60dcc1d483bb1dc5014e1b98371000609b4029800d00260e0c001858f0b0e0dcc1b88df9097e442c12e84c7091e15dc26b405380a60d647be83af1efd09b61b9837104da3f6c1e38fd684db0ed41d78fe480a70dcc1b89345075e3ec2001c58f0b0e179c79c8f31001a004c2c7858706e60dc41418ddf00063fb40d08f5a80070e0c006801306e240447fc80ab015a3cc42c3858f06e60a0c6ef8f3900e605dc129810906ce0eac7b28dd71c22056c029819d1f8e049c1b2826d1d0a409c7248465000540460068f310026161c2c7837106e60a0c6ef8f39200606847b04f3986e60dc47ec90111f193cc62c7858706e63cc479c85e720053ce61b98f311e7206b47c64f3186e23cc47ec90119f3e0eac7c04f318b1e161c2f383711dea0eac0d68f309ff33fe47f183ab20213fe61d883a71fd90e0e1b883730706355c7ecc5870b1e179a6bfcf81075a3e326abd30f076e0f341e18fda870735fc1c18fd906ea0ddc6ab8ff9262619f427784dd09d225944ad854b0e120c2c2b1852a9ff3163c2c385e71ff14c4e1b9837126e64c461d483b51b01355e7ec931112ea0dcc38e89071296355c4b284dd267d355e1b983711afe0e0c7ec83772196158c47584c109864304322867b0326232c7fc817d1aad4c462c785870bce13bc7fc4d95872a23ea1c1c3831b293fe61b98371262135fe1b883730b1e161c6bf93130bc2367a4b0c96106f625026bfc5870b1e0dcc6bf83a926d9135e26b896509a2256a6bfc5870b1e0dc46bf83731af60ed42f08d809fb33f647fc83a9076e0dc41da8d810b0e163c9b785e0a6e735ec9b8c3c11b193fe67fc936f9fb2110c1c14ff99fb20dc41b9858f0b0e3fe46bd936d878217846c64ff99fb20dc41b9858f0b0e0f341e185e11fb53f661b883730b1e161c6ca8ff91fb24c3a7fcc37306e24c4c6cf8d950b1e161c7ecc4430bc1)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7a1bac3291a19065e4078197035206b40ca8f54832f0dd40cb8df28c570d3c3884179903618ac0bc8131069e20c240dc179103518ae0bc8019026100962cf8024882318c4340417980060fda079c3b1079635ea006c34b20ed000e0bc8131001a000c21e936b0a8a17f4079400d8c5600348cc84108b2b06ac0ca81ad1ab9104620885950b0e18c4001858f0b0e179c344462b82f204c42218002897f0dec1ca84271fad104690b800d801a05e409880030026005c2218645117e23ec43c80a5218a1dbc3b188832352243c63480b2801b05e4098826d000600348d4841109f613f438e84be882300340018179026246a4136862b0a06432c20882eb06e21192315c00302f204c422191428bcb3c3c78e819f1a8d0dd67a4819b1eed00360018179026219142218013001a005c04b837488231c744b0892a86eb0294059436798724c9a0bcc019000705e40988003129e000c0bc8131084a16542c7858706ea0dc41b392790816025431584110fb10d9e2a685e482f3000c1b3842524b205e433386731d7d0d9e2c78587124e17849b441798b2a161c2fe86290a8a03ce0109362800721fc0bc8003001a0dd41b8801710ba21a41b38097087e03ca434c54710fa0c2c384485d90ba21a2441c89b113a23da43fc1790b2a161c315862d10ba21a421f925890bb0d3c83b887f02f2000c0068017110621742a2809706cd21762ca856110b9220e2ca858f0823468432543678b2a161c3158561082215142b683671de110462ca85870c560dd41b89055082232c41b3c36712f222e4302894090ff1794098485d8b1e4154325830b10791796390871b12f105e62f281310e4205e242dc02110ba326a2f2c179000616542c7837300260dc48cc864b06aa071442d856d087e4d8c185800b004202b405485fd04461c240fd85e5215e19a47b8485ba4b2216a43ec54726c521a63ec813090bb1994657485b8e321c8c487417982f204c42ca858f0c960d544184179800616542c7864b10ba216c2b680ad124e05e49b1485b838a0d5442e885b044615848df8713016a242c8aa8ec906b23ae242ec5610026002c82a85450ada217242dc0a910b5217649e85950b0e0dc42a386291daa36dc778485ba4b225e48cc871d121505e61b9837102f1215619481df02912046194881090631c9438d890b20ee25e240dc72102611f66392887c800709b409880030e42249a3a7c5351169189e9b4837306e23b5477183ab1ddd166699b92228a6734340648d18897f0dcc1b8896b12a624ac1ca89611da50f461ca841e86ef0d5431340198e4a00620bccc4b186900661bb834f20ee0f442c385990d660ddc1a780190882004c0068371002e0d8c90280970a66493c4838645014a02bc09984bf0006123c48d88d3019a05e2299c377227e0c2c00c8441069e003400b9205012e1594299856310d21414001889f1b7114ce1e8801908820ddc29a885d0aca430493090550c6a20c42a743d1979e0dde2b2853311e6000c277887906ee1c6c487892f219e158c27f437790f223cc27780030a6615941bb84ff0ac624ba1bbc85d0a6623ec2aa887906ee23cc00184f91206006447988fb072a234443c84ef088223dc1ea85550a6621742c3837306e215a468b88171036238481d882d0faa431420f8421117e18d404c857b0ff6097499183d086ef23cc27780030aca216c28290cb0ad2383447040198e9e0d3c83b874f06ee00642b2850711590dde1a78013002e493c483836320ee191405280b5026622b200cc74f069e16542c785870026166400b8019249e241c1b1920520ba41dc2f386450d661a240528631016a04cc8b740b1a6b24d5a00cc74f0aca161c00c8013001a16641b88377002e02c43ec80df0922122c47f86b3265e025c00590550ac614123eccbcf0e9d02c63a7834f119621742b2858706e60064009800d002e145c296854b0a92430493087130c6a0294418903701fe4b5c8de927d099a01cc3448569016217f440b8819010a40ec3ec88551106229c43f4855801a004c03988cb06e60dc442a927119f520c64658587003200342cc837101be1acc24784cd0ad2205c40c903b0ec6224442a8831218e0d2486288e50e8a432c4a348319ea622ea3a7c879106214ce2998531121e1d3c47b48319062217447d84cd125e158c48f492f91f6155442e9261117e248e3b690c4923f23cc1b98903072a3b8a489c309246d241e1a790c10e22158c96b48cb8aaa155c44148b58ad21fa47a9476d8eda15a2456c0031159218e1a4933090bb21743a78863085a1d3c456c71b1255224638d889090bb2174497842d1225217642e834f085222b2458c0c7023d22b683b88638e36254a42ec85d11ed2186042895690ab155c430885510c621b686283d5013610a48d1486989e6136443441ef8a761a7c82841318262003400c8017002607bc48f874f126a36541b8837709d622c404b8089124621b42a590cf1117037c248486d916a0064006837112b603841bd8dac89d70ce430f8704826304c448388b50642003400c8017002607bc48f874f126a14fc0a387650ff236544368697115a222c2a5895b124613ac94748ad8262241c6ca8d1c911704c4483896d116a0c840068019002e004c0f7891f0e9e24d429f81470ec61ee42ca858f0b0e16641ad888b119608bc45689658672) (ReplayFast.packedGroup 6 0xea42638b3302ce2a4a011c0411e063abc761802300823c0c0ca8ea11e223c320d8c1b51d8506963768f0a830706ac761408b9d5a3a82020c02300823b440458ea10366066c6a0935f1d61022e2dd8e9e8083008c01d81bb036206946a08ea11d621fcc2dd907b01b605da011c0231d8500f68888eb08047008c78184cf1d4200f404581831bde015402085d5836e3c3a020c0231e06022c77d84cf1d4201041b285d48083010478145d58dd23c2a045c08b1a81060e0c18ea1099f008c75141b9a2223baa0c1c5bb007a02640118f03196a022c6a0818300b217546ef8eeb0b9e3c2420e865b041e42749aa80b3048211042678afa8307008c78181a11d61022e011807583723c0a020c6f31df5008e76180231dd61df46a081831e29008e7618ebf1bde38b43a98ef31e5236fc0118eaf1e5236fc03a85ad032a3a84020909d1e0e0f7c0458743105245d42df8f088ea73afc21287531d863ac40ca8ea126aa02ca75fcebf00aa017c6a08f1b9d62067c7614f0fa6a23b4275fcec31d7e3a847878d41196a3c7c78ac19f1d613c3e65a8f1f1d6200f48bf883f043a41ec76183351e1a37e406a85e9114e4692786c19d1da13afe7568eaf8ea63ac2756c1951d853a8e0d68f029d3b1dec77546f38de63b4228ac53d07aa145274dc00521313a3e2a58e498b5616a43814e4188e614aa3f9c02f0fe538e609f88b90b810dc68f8840c816302c474a425186a20c1c127825111720dc271bc351038a088c0c283391c6e22e409f92769c6f0ce41a881c50b8242ac1b84c83868a320a62dc4f918b5310e1a38c42828b14ec0a244d58a7e13520f7c0cd03dd0a5601482949c6b0edc9884cf7877a33da2d2c2310b49249e27b89268913150c2444c2f866e46ba485c54d25a5097e2d590f4804f097c01348f3861e23ca1ffc061185d09661ff890a843b16bc10e4255864609620bfc32904a9056e0ad817e9c6704fc8bd4c838466320a635c2c918d538c6196923e99930d1c6644e2f8ac642cc61c89789c43158c4bc87129c37158c70cc333069e29be53790c09c1b093c07a90f0997f025465f4ded89f646da675c355063108364188ceb1bda08346f14d558bca06540d58d54803f151c185801f0e1137f615b8245256537ce82b81489bbb158438a4dbd8dae3b326dcc3210a7e051a13ac33504e936c627d91c49b5f11144a04d1d832a06b47b74d1b9a3a36f468d8daf03ba36c26dbc22f06b5310e0788c429b5b15349454dab845e1fba6cac0eb1ae135f627089609ae313b44014d618c8a08926a8cd511ac23d440cc8d709af73c540d08f3e8b233d1c0d08f1a8b133cbc7bc81db1ba105762c8858902be05742f390d889cf139c9b34d61835606546b04d79a68e422c75681991d31358e84b91bc9abb1a5c13249618ab603b44b04d478ac2498268ecd1b1d36076c75f4d1b83c2077c7464d19848a4a62306c60d1a321c5428b85210e120c242fd4d19860a0c3c384851b0bf533ee472848298fb1b144b64c69856e4ad2633c42b2361316e3568dfc93a715944e9916b13b1274e218843513a5316611488d30445315e9888d7a98ab03c415e86bf068e410a621c4d31a35310612482df04f130f637b85390f61253e4a787609873073474e4c2b8e4a2daa57bc5ab0f3d29be49a871293f71c6c5c949798d8a1b042cd41f5a32a07d43a24371838a41fc111905906e207e24bac4ed05b2200a4b8c561069e1c4a4b6c5630e1d25ae2a3857292c30d0c4add04f02a5254e19b8706929f40ec862494b8ac2151c38989350e29251e93f90c4928314ec066894a927b03b461e41f58ff21dc20f8c1f103ea0c62045c1df011524d62e587090bde039a497c061213124ae2f785cd0b35249e2af8200923f151421f8574923703d407c845a84e3155c6b1856883e700d40f9827124d5243e21c86cc921717c403d83dc8007000c620490780064c0a0b1c00302c5240e0018c5a91ff000c96548fb800630aa47bc00318b1204e001881291e7000c63348e580062bda470c00324150586001816091a7000c4fd429180060a42468c003241118fe001863e81b3000c06c48cb800649d245fc003250d22ee00192729173000c8fd48ad80064762453c00321d1227e00190e69137000c861450b8006142a073c00301cd166e001859a8037000c00d4891a12e162c1ee488380620e2a40ec81d055a062a43ed031098521a6434887d14de180453a487d8c12180c5a04869968629dc3028b5c8fb301648a346278b92333a2f0d2ab0f71163e92a91ab1671122622484f70911051606481448b0f0d3c87044d5865a022482f44cf807a224c7008ddc83cf059c0f3445b8006023c97d43739ca634cc0858e1e82f3133c0bc4371800616d44fd40478006011c005426d8012441a0bccbbb178213544e141319d4604c469e819f1d5904c60dc81a11a5d006604c8c548007000c43e4013884e0dec7f4400384da004c27d80030031014e3fc87da8033158443440178ac21c3a009c1790026005c4798723124d005e00b813104da163c2c380130bc20dcc1b8862708b615b42b59054802f05e400c401382f21f640298561088602d4009801724c2029243fd1430a0521f60bc87d890f3433c28047d98262006600c87d890d31c54387835325ad21761a98714906302647578cea90370d2c902480f85ba)) (q (ReplayFast.packedGroup 6 0x157420f48c3a36e1f848e2890890170dbc1b5880a88db1a7c23647e191361f84461871d127d230e44d87e10ac201b4391893a917f10fc882489b8ac2247a449c559122d0f3e1b4836b0bb610bc1e7403d8abe00f21c3c0d900360e1c245482f873a42642c0800507191f86391882f0fc24724449486f871a1222417c7e1238920a61ce919f11351f862b087e100da21bc27e87e110520dac221871d12be223c4948969188623bc08d86c7105e2544459c4271dc5223635d84a090df20a42818543241e1f823a1c74322d11f864379259084a1f82437c72311251f86391853f06d20db443788ed037622cc04483ef0fc21dac98a486f8e4614fc4148967117e21bc27e895d1886223245fc9670d7e0cfc08480ef0e92140c86788da9137190400b482989ee13ec2af84cd0e4620a4036889a905321bc414895c80a70fb402984669177176c1e748b99d360e2a3e5c09b0f9522b61aa845a91371c744af882910e1224e38e897690971a7c4a0482986d20dbc29d80c926ca3442412c24905be230a406c5410a76257a405c7431002128a3ecc5470ae91f3e3ff87f48f970dac1b6855d212205523e3cf1307dd1f162ad932709c21dc483784708f870dbc1b6855b09c21ec440084708f831b2426347bda30e202a3a9c5390ea51de62ad847110121ddc3a182fb0e891d4e1b4836f06da1bdc34d884b101911c61b7836b01da128a236c46d0a1211c2141c2831af51d2637c8cdd1a311d0e1b6836f0f611d0616182c9057a269a39fcec51d9a0eac763470180c2429a37fc5470e151bce2a384010e121c0c18283370b6e43b48bc440188024bba31fc34f0666153431f46e98396020a34ac35520c51a2e34580c7019a272a345c9a901922cc20aec15d1c6d1a0e0ae8e388c7f057453745d582ba38622ddc15d1c35169e0ae8e208b3f0574717459b82ba33ea285c15d1235133e0ae892a88c305744bc445f82ba24d222dc15d1295103e0ae845a880f057448343a382ba23fa1c0c15d11f50df60ae88e48597057447042a382ba32ea14fc15d11a10a560ae863e81b3057406c428182ba232a139c15d117d09460ae88ba8443057445c41bb82ba22b20dcc15d0dfd06be0ae889a834b057428540e782ba039a0cec15d0b35006e0ae801a83070c1c380869482bf3c9c7a8819b1f5502e627e91b6814f101c0cf81ab1be1027e09991c4811702648f240758a86140a036c5472419017e6a7805f1eda06646d1405f8366066c6af404d82ce099a025c2cb260901260448c891139011619a8438808710f42ba404186aa377201ec44909ee1312014c8930072123a013d1df249a1c3a012c6870bde1a22011c16b02c50076151829f0631000676180011e06008c770801d078a35041d58eeb00b60f040138efa803b3b0c00e8d41000201d200ec0011e06007475081ad1d850076012801d1d6201640008f03004600bc76181b70baa3b4477d83651bf24d7c230848f08be131c5ed4027835a17540178ea0804b00f400ec0011e060684761400180023ac40458025003a35040118ee10b5e00bc3be8eeb00523bec0208e2d004e04cc1b280730bce3c2c02a85c3070237bc3e18f08804f00040138eb0808300047588f11004d00a60208e2d1e2200a2020ce690b863c2400e8d410efa3bac01280411de602ac2f48def1d8619f489c87cf1e0d010673485c31e1200746a0877d1dd600940008eb100463b8420a8fd50f961f0405c837c80533b4413981a4804b00746a080231dc2009477d83a90efa3baa012c0011d620094013ced1033a3b0a012c0011d62022c00e8d410266000475880231dc216bc01783a31cce179c0398e611dd6170c02a8ec3074e3c246f78ef3009a1a0c783401d9e36000600e80011a82008c77080411c5a00a476180251bde010c01387c70e8201b40d583ad1d421a2c77540279d86009c2e48045081e3c1a022c0011a82010471685c900463b8465a859f22163c2c14a838103560fac1d68ea11b7e3bac01a80671bc1009600e80011a82008c77080411c5a00a465a805f0ea239b47848eeb075a0124036873f0f820e0478580451e0e06ac0128ea11b7e00d46f040458b56009c2e48220804f00046a08cb51de6009c76881af1d42011402f91731bc1011600080b4804f00046a091191cc201140118ee1077e00740208e2d00521724036873f0f820e040dc401d800235040208e2d022a042c76891191cc100060208e2d0b9232d46fb8ea1009636fc0008def0166103c78381e100463b841f58029003a1d243bc910b004e3c2a000c04b1b7e008c7708cb51bee3a842d380590b92010471687511d863c240008ef3081e3c1c1f587bd104a1f1488582951e1500060ed80231dc2197c0008e9c809702b40538def0056016477981831d3a398402580231dc232d46fb8ea10b4e1724667828100b201047168393074e027c77d935102bd027e230809e82bf32d46fb815f1d41060e65a8df71d4244640afced103523b0a05cc3e507ce3c1c0fb8dbe808301046a081831d423c440af4041808212543ec910f1df602e423041b9a2163c2a020c04103724d7c6a041b980823c440c18ea08363026405a4041808235040afc1b11da1010605c8059198a172466783511c9a0ab4016815f00b21724667824f0036331465a8df71d421f6477d80231dc2028412881b90726) (ReplayFast.packedGroup 6 0x235c19b824905be1d7c3b087f5028e119c061869718811d7e2ad836f06d640ec3ff8153231a12823a1c36f10951b6635f836f06d6138407784a6889f152c3838703060e188c309837d0b3643ac1c043f583da0ab44b9826b12c60dbc1b589490ab20fd44828333219e222446b844f11d20d7443580ed09c2031c16a84a30ebe047a227c36f06d61afc078907118a90fd60f6826b12c61b640f6894904d6258c2ac836f06d60fd481d87ff0942222435d90c511921c8c2bd896e87eb07b4156897307ea152c40687b7064207b4156897311120d0c1ad8965047222ba1fac1ed059e0b0c16c88d711d230bc435437f889e3182135c26b0ac607b415689730e2625b4182834f06aa222448288c90e860dfc2f7863d216e25bc4a483f5126d1d0e0f68889055a25cc383854d126e1c140f682ad12e617f402488af09d625bc4a483f588561f2a1bfc1ed07ea256413585630e260d3c48290cb11d225b415689730d2e31a446b837f04a10fd60f6826b0ac61c4c1a7890506220c144b682ad12e611242a5928107460dfe320880c85471c5462f8305054614ac2f8870884d707b436488e90d8a0ab44b9836906da0dfc4ac853b0e8609ac23087bf11ae0cdc680825108be22bc382854d065217f449b80891b8a0fd23dfc53b064a091434f82bd019a47d443d426b83da256429d88e904d6235c2fbc245057a4a6a135c1ed0c7a191c464894912de17dc2f7870d055a25cc1b4836d066e117c38290b70a3a24dc18c842b04d622bc19480890c0a0fbc32192148e8707b41bf895903da158c15689732182241436488e90d821b14391871512de0c14140860d0e0a118434b86ab18d2235a1bfc6c10d8a07b415689730a960dfc1408703035e11c631e860c86ff07b415689730ac617544068904855b07b423885410dee07b44338963055a21ac3e18888855b07b44338963069e220447482ad0ab62222156c2e10a821bdc0f6837f01d20ab435d87430db3137449042ad8f7e0ab21bfc5410dee0dfc36c880a910307b435f88890ab603c41bfc5410dee0dbc1b5836d06fd21ee1b4836f019a11ba433c56310cd21c606382d520a5219e0f685410dee0dbc1b6871912de49844a488c9111243142ae9166895703c451a90bd0955192e23085a712da0d542e6864a90cb13644b4485f95ee3b6242cc4e51109215e27288fc90a713642728954909310a447c480d8e4625ba400c64118f91f8e4a6836b06da1f862aa841e8fb3158c31f47d58e4a1c84484477986d60db420f87e30ad117562a585d48ed7076c130475391e22494268c911265e24a2264c05b263a1322238c71d12090f3e0be828e83db07b4268876b128a157444341ed89a21dac0f681a512d20fdc31a8471079e0dbc1b5836d187a1f9420f894489a313443a9855b079e14ec0f6836906de0dac0d289710d7612843a188010dee1fdc3bc887108d2480c06688dc8ea7134c1e744d190f60f3c23881ed09a22032238c42508e214b48a044718ed611c448e84250aee13340f681a512e224a435d86f711261d0a238c425228215142a384250aee13340f684710ea61564213893f12e21bdc35d87428ea71514496854703da0f3c4a8834f23320d84454832f24622352238c76b1266109c4a241ed8fc223e43f0887708e2243492c8425079e1dac48088f109a21d4c04d88bd06aa01048bc86350d7607b23a9c76b0fc2240443b855b08e2243492c8425079e23c4268836f06d60db4210898f0fce237c837888d023511c63f08877079e1dac3f0890111e213442ad8752879f1f843ec847110b20f3c43b44718fb21f848f488fc879f1dac3f087d91202156c47884df08e2201440487d50eee1d141a488bd1a8e24241e788f88fb31f642a1876b06de0dac1b6856107ee06944b886350d7615d42b98425099a13f4424885710a615740f6841f12d21f942a092f090af219c438855b0a821bdc3a148538a8615842ba8573099a21240d2876b12a21bdc4a285410f8521263b58887084a20364b886bb07ee18d444081ed86de0dac1b68559083e07b4250474386de0dac3a147d9834a25c435d880d12be1bdc48c876b12aa0dbc1b584dd110a156c3a1476b8fb2230c27d876b109203240668bcf10ad212646184f710911dae46184f70ed6212644288c309ee13ec43287d906d625c486584bb096e239c0758e568ed71f6442f853f118613ec266836906de11a43fe876b109222dc42988709093217c2af854710922342429c69b09aa466442948b78fb21f341ba88ed233222da476c1a50fb1217e46184f70fb2157c48f89310a760da4266836f09f6217c06484690ffa1dac3e681a5127d2396034911e91a314dc3ec88c3099a0da41b7836d10ea225c2fe869700a5010e2a2855f0085212621285748fb31f8446184f711fa1f644868539099a0dbc1b4869b08ce1fe442487fd0ed6234427d885911ca23d4064832d257e052a472c8d1084a486a3ecc8d1084a157c3ec48d18fc2234447c48e18802228438148d18fc221dc3f0855d118613dc47e84cd0ea6243427d885911e2157c468806d121123462ae836b06da0f3c3e9903b105a431c20f88df0c6a321a3e5c3490f95232e38c83d287af0f5c0ce48c38fc2230c46591c90e322432465c8c307ee069431a83f10aee109438c836b06da25444af892909d20f3c3e9882d111e))) (q (q (ReplayFast.packedGroup 6 0x22d638d8b6c867b0cf44888973122d0cf686588b506920cf44d28b6109e603ac29a8270934b22d44b9c9730679133e27984ce92e713cc29890cb0692155c138856901d6205c81d8972916b289c19e8721146213cc298896f0ad222d440c8a0d0ec623c497e433d90d626ec19e897e931f0dbc4de433d8ac6155c2988721138a11c44de90c501360f5481d833d102e1b143608569050212ac96e4979838e07241ee49778df228324b9ca19218a2d8a4b7c5550aae28a24b4c22f1329259e44e89638e362a324afc71b177d25760e485a692b31c845724955866e1aac38249518e4228c24a6c7211755252e36e90269293158c8658026928b33b4137870492873aec755819f1a751f4684e87d103f51bae7228e430dd638f2149c1c5052524ce31e8932891715241c2848a92831724340493f8e36305249dc12d249124de45381f8926b1c8438d89f492670d3c2d34579866215e40fc49318e361c84587492d8e36268a495c71b0e42308248ac91524d124a638487050a960bca1b6c36d16b91f066928e51033e393a07ec0fd0f8124962d49242896b145c25a49218ac6321a43ec05700b646f20c9c193098518a60ff89190c510a0e43e88ae83370a0c7908f4d03363e7a08ccef51d56068475d411182223482082c1051a4234cc08c8d3a8e8f16043a3491d9f36246c80b865b203d246e32a8665203124660ff85b503f1245e38d8bac92231c6c519490f88e211840ce864112d9243638d8bb692131c6c57349078e362caa482d065255113c6278827092030f5404d833c91f71c94390871b17950a1614288fa91ff13945de48fd8a96316a47dcb6516c20dec5af48f98ac6498247ac5630c2a189447b8461216523c6275847110020942477c1c9198123b6230896c91d30de420648e78a9a101a46fc55507aa10a421044c58702167a07dc4c5098203ec8ad48dda0f607f246dc031007604da46bcf3100621cfa46ac1c519d5234684e85ad1a85233e17387411d95230e47b81608beb17d445ec07f07b91d064618741117923362728ade9193245438a48c38e82230a463c557147d230e16c82cf134922f64d882d5162122de87d8b2b0d362c8a457c5191c050ace12482b288d71a6c23548a9914e020a44cc3852671224e888917720c5223e00a8451232d21ee07d887a911b187c82c488981f6130c02d8136910f13cc27289dc910b093c9514881858e46e22c3d1df249a161a43dc0f7003521de38d872114bd21ae38d89c690cf0df42bd48658d760db242cc7211569215e3908a5690a7279c83a89ec9093189430a819c9017318c7294727901a1c9c405480d8e422f0a405c72517851fd631b8c668fc70c940a4457189fa15c21f7c37b07dd1d4e2ab87528fc315545d841ed8e46309a060c0c10035056e0f6815a8fab2b843e5d0c517611f1606493328f871a5c3c847bf8a821be23bcc24523711d7e623890e8ea71554524474393ce140475d46d98e361342306c71b161113463908c26899f03ac13844678ede1dc439787a5255d0dbe2ae836e87eb0ce422d43ed8c1201221b7c637013643148478c6686db4ab4863402982e2384c01442a392da31f4151436b88be133c26042ad8ac60ab21b4c5630892152c38187090d520ab6182830b0b4e4a0438a426b8b6e0e220f6c26b242e07b438d826b0f7e0ab431e90c10ac61d7c326835703da21941b58429085a1d4a156c1ed0e361efc3af81ed055a10a421684d104d50ab61b4826b069e169c0f6875f0aaa14d41b7836d07da1de42b48635102e18ac3d986bb0dee0ab44b443ed83da0da4135834f0b4e1c6c432436984d607b42c0858306d2159c38d83ed07ea1efc432875f0ac6498444787cb11990fd619983a287db07b41b484e50e42159c429895d0ac6498442c89430f96231a1b4c6d907da0da41b5c1ed0ebe155429a836f06d61c6c44787cb0ad2233440b857b24c21ffc35d856325b225a21b4c3ed0db2160c2c0826b03da14d4199861707ea0e8c922869704a2145c1b490c1128618d42aa877886d307b4135853506d20dbc1b5836d08ce1fd441687432182235431a87e087db1efc13586d903da14d41b4836d0e4218343e1934b266a145c2fe90c107da18d43eb882d0fc51f0e2c187bf0b0209ac19983a303da1c844ae82510e86236a3dfc1ed0e361c844bb46d98f7e1b640f6872112991efe36c842504d61d7c30b83f50b561a223afc9510e3607b236cc1ed04d60d5c2188429085a1c6c3a9460d84d607b449d871b12ee0ccc2a686230e110fd630b933484d707b43ea83f50db21c6c48688f90aaa1d7c38a87110c1a158c43b86bb12021364156826b084a10a446f88f506fa35146d6475f8db207b43ea88f90e362434320863d0ebe152c0d784ab12ca36b42fe8899118a23d23afc1ed0faa1b6431a88f90e36243447e885703da155429a87430ef2233c2148337196623d236cc72503d912ae2a581af0e050fd60f68725060a07b43ea871b121a0d5443b88bd03da32cc47a88490f9623e2156c1ed0a6a0dbc1b5907325b109ae0f6855306de0dac25541ed83da0fd44ac826b12c6134c0f682ad120a0d3c1fa89590a7609ac4b1836906de1d0c46b905d10d6032423487f50ffe1b6481b88e8855b07b41fa89590a7609ac4b182ad12e60da41b7832111120d0c26987c5188621ac47483530e86) (ReplayFast.packedGroup 6 0xb5410f41458e4a051236cc78b21f110d681e82fb863e0d046db42f5a076431460742ef8ec21ffc3954145828a1b641778951028a054c3908bc3086203b426d85570a6215a43a78271102e2ca417d90cf18190bbe0a987f70e4246643af82ef0852155c17a90cf101e259c3b78763147e22746218cec85eb0bd421a42ef81da136c2ab853104e20bbc298856910321d8c4b98d0d113a433c676475f82a6466439085570a622ad431d889d0ec620643af85688fef215c3908d5f09b6154c29885690e9e205c40c8a150ec61fdc8678cc0886b10a421a87650eb2231c0638b488db3051447d919902a624fc36c49738a6215a440c87630e9e227453a493f98c224fc26d85530a6215a440c8763113910d621a84290a621be45a44967a18e2e0a49fc429086a24fa49ecf530ff7031c10f44f19cb621e42e5415984e210a46218bae828b15940a98159028a2f3c08184f1067a136c72d887912cd13c62988a2d16ce03ac1a384f117351d4e1a381f58e362b5a0acc153028a040c298815903ea0cf42e5c74105ce394a19ec0ef01da28620faca2d16ce172c2ab8cb482b3485c0a981f509b6154c1a78531240a0564322857b21c631143188685084a0cf42b4415989b6154c2988a110852293c70c80c710c6056456741f5869e48143a941458a62054c2b287fb206e25bc2798973186e433c2808cad1bba05142b4842914522b745d78349019224f436781f4828b205c81d814507aa1ecc2228a2b218a2b7a0a2c8190fee1d8c40b8145175d37764b78531145a2ec45708ac38852248a4b9d03712ee259e26d896f0a6224444b980ed0ad209c440c83490ec624244fb896692ef1c6c5e247fb8a621fec90b896f09e62b0c4bb8c3788e2191493088670a2e185c724868095872c9461b8bb0922708b473247fb8ff6244a4bbc9770ad210a45148b2110c62b724bbc817103240ec3b189770e8a0d2437c8abe922725bc48384f312e61d3a3fdc3530a6248143a987fb0852293c70c86f9018e1d943ac8e0a8ff7136c2a98a110ad2191440b881920761d8c561815101320ddc3fd89128ea714c43a98e211bba1d8c40c84f31b7d3776298871b1bb9388638d8c0e9c3720f41b183090536089270cc71b1695284626d85530ad2205c40c903b0ec6284456190c50e361d3c5644ac38e361be450b4a1189b6154c508874f0e8a0d245614e1382ce05f4745436d86da15a2705c2d5118d380e3fc8e0a99830514529475f88521d7a606c5530a622ef422287b307aa2ed2534c32f020609b412482dd225d27de1aa8c93038a0cd41bb91dd01421a0c11088ab12051d7e21a8c0c85eb0ad436f4145888a34340a280c905e9172e37c8b2488d3172c3af43e386260c2413c42f588d20bd41f148c789b648ea0f3c23b03cd0db62148bb0867b206453489f682a70cf40a9836d198115562aa88c6962b0b3458a4ddf8df22c7a58ac2c1162933062b19261129b1c944a6436d86da054c6ef8cc09bf308ec95b4df18e4a2ed266ec7251515221e2a5928306d117561848708898718145e5404d85aa0c8c026415382a6337419e88f91a85054e6ef8cdd02a60e4e39087251389054e4e9833d0ac6155c2988935219630ec47a85bb0baa18d428c8df10ec21d8c81d882d103215a4266888707aa107c1c984c301d2054c1a38df78e4226d26f8c7211bdf22744ca4d5f8852357a6f0c0a10146006a66ec36d067a15946ef89dd11ea1c8466e8dc58e4a28c266ed0cb1b8a155c2988725086233726e2c5570e42371247ac3550ac6496c38986c10c92071419c88c3109246ea461c33906aa071464988c30a3a00842e085fd01221da4385816102da1a941c048c386aa071447a8e010ed202440b688c29bbf23e419e4a69902e206481d8763218e1be444e8a689bbb1be444e8a7693ef1d8c4fb436d867a0db447c91a110ed36fe214856886db0cf447c8dbf06d9371640b881920761d8c8638a3e9b7f468419e436d869a158c86587130d7648bc1b64d7b8e422faa4fbc6f9113a27da6afc4351499353e11089189a871c844c44d418d3a3d1210bc34502fa085a699c71b1415346638d8a4699f71c6c5f84ced8e422aba675c72113fd293e38d8a4e99bb13cc2b44cc18e4227624adc0eb0592256a65dc0c702b132d688d90c699131c6c3908c028aff2274044857e83d70cac30486f7113a02243b08767109e1eac3c381ea990f08b495b4c618e361c8455e4c5b8ee21e941e7436d8aae1c6c390836d1725311e38d898a867b0cf48658c3e988310a499b4c3f869e30f61b0915f06c5280638d8a00986f10a43a74bdb8e362792436c55710d92c4638d8b8489e310cc2784af7845a43e2162c2c5079d28465088f53130929be30d8c3e8bf317e41ee45cf8b9e320252bc4e3015d29263008605132d28fe44e8a7e82df088442481ff03fa0724453816f0339064e0c984c091630b5445845f98bf20c62486c4f309de13944e545158e4a24321cbc6f70a29029e0538396923719ac48d4871864a21c24eec8fb186d223619c888c93530adc7e449a588e20cdc26782510a321c1430b828108c2318219ec725067925ce214890c899f0cdc1288706867b0cf4115c22b174610b45ca422b886608aa218c431175610a45da4431886210d45d1433d8e4a0cf456d899b140614c48658acb068e133a19ec7250679)) (q (ReplayFast.packedGroup 6 0xadc122826103a61fba10cc9dd1982357c5d9830116d20ce421582c70432071482c8085012205845938e63048a1c2c12b92a482c30ce40e281fb20b20d54649816d02c2192432388f70a3a101a10ccbc715c618dc0be82351bbe08643c787df0fea1574517442b978e2ecc215830116d217f431285dd0042319c172883315c607141aa8c9311ee30c40488160906718dc0be82350cea20cc3c582191bbf026c5174c678bfa00845b482c7178e177431283391bbe23545178c6704860d540e286bf23ca02648ff8c590b3a1a4c7e84ddf858e2f1c2ee8bb315c618dc0be8e150b2e47f47ab4c6791ea2f023d6c6bf058e03c46ff906d079d108e19287ac84af0c9412b869f23050c0629f8339178e05bc5178ae306922ecc1ea842b0c6e157404d8c670fca20b44198ddf046a108c18090cb0e121ec45e0854b088a2eea6efc5fd046a177433a4ddd978236de12b91c703dd357e5e38a891a9f29245d94ced80de006a660ccb71a9e1c8c6608a5b02de33b45c748859a3241a412b416f86aa071419c815d01461a0c44290ab02de061c32486949a33033468c471781361fd22e7c353214a39bc2e787169a9f1c8c55c8cad14b5035e06880d70035346634f8dfc99f7093c6a74ced91ea315c6114cc194b60d0c60883211616431481d87b7196b08cc16b835a995b0d0c656488789f211244434cad85ae4c12606c9fd1492292a57ccaa7181630345c04811991a20445248af8991b2a9c1b78a64991711841bf4c8986720da430a83a2840313e41004c579886345c60e90cf16b1303696a889c96770224544481586fa2052425c44509a6212a579d1bf0c5d262e865898a93b702d44ed80b693cb07bc8e3918a93b7138c03c80a488d7111423549c58e3a27d24c6c55924c50fbe29b83d5084e0fba4b4c98d12d227124c6c237046226324dec33708b519e61a586451c3615ea1e8c55907aa109c1e846398b8a1a0203ad28913e2485c85c40278cf218e40138075187d07ae0e181ea9317457c89f40758c9a46dc2219141219601d233cc639004e351c33c484d868208cc4ed46798c72009c426867912fe46a44e3899b137a431404d876f0ec616f4042898b13620bac646498b8ac2110c1a9811b0e2a0b2c36186c70c7a1a24492819c8cf318e4013884d235219e438e898a93b70afc1ad4679a3521c741a189a305ae0c84119835b0cf21eda4ebc37d0235213631c80271a8e2132459c395116526ee97790b10d11265e16787ee909b21344cb871d1375265e4cb871d1335265e38e898d132e25fa426c639004e213492e89da932f22743b0903b218a26f2426d25d132e268c4c5889d0ec219e681d90c513c918e633c91990cf2275c013899315e618e44d590371366261c44e8761207628d447c89ec8c73275c42686391325213633c91a115e518e64f9869d0c72213439c889c95e7267c4c989d715e627cc1958609038608b42bf4af3a42e19e2478c0891bea22722f0c341056e09142f082fa82ff14fc044817f0fdd19e64eb80271386422433c898711e226cc567c8f9159e27b2478cc370cf3270c4cf898715e6264c8448987138619e44b284eb1366152c34b89e918d2310c4d588f113d919e64c390cb12ca27844f6854b0aba43144f485010eee11142698cad0cf12bce4cf89e115bb253c44e4acf9a2e310c4d590cf13d1292629f8605011222748cd88d8909f310c4f64027804e261c4278a490666275c4f889e106de20f44cf4a49804e4a224cac37d0e2d009e42781a5004d21e643c865d254121e6760866f1dfd009e427802710f227144ca89d90a8e29244d0822f068201243f785fd059e1c2419b89ac949326544ec88ad066e26b4167898906864c1243cc72313762634302853f113a02243b387dd11b226f23ddc53f2629009e4278a4910f2271416b89a10ac206ec01387bb136921e643c87231375292642783391159291e84b827f25c122160e28351110928469908d5718ad263e4df80cd134d1ad616986b490f3213c19c88ad131e21e2148c2910ba6005a4c7c723131e25fa43cc7231335213e85d885710f2284442b9199109e21e251fc6331e09213e38c83d3132a18248a0933b0a86213c34d89ea94231c644ec487993ea276c29f9199132e292444e80890ece1f7446c89e490af215c38e87191389215e4fa8723138d1eee1758c8a8aab310c5d244f18206172a14ec14512a20a744a64463858208cc3dd82c4853b25440a281530aca0a740818a11143a136c49f84f0853b15944a88535028a054c2aa8a1108e230dc50e84db144e03b442b876f20761d8c40b8569147e109419b90cf10f2231c124846321fe09b414e837d219a411a51fc7251bbd289e3928a26943b1c945d34a11828a25ce392891692ab03b43fd4951a42e25423d3c7a7042d25464aa832f02a605144a884db0aa614d46449037246e040c49f82b512e633ec38d8a47068e28d435f82710ee21d643d2906f02420f3c14784a915e6067c20a86451ce125ce38d8b7e92cf0aec3fd495582a605144aa89508ff71fec37c495589b614d468c80ed0e362d0c10fc21f0df1254638d8bfc8e7b142439e493f81de03b450e48c788e2133c13bc58104ed215e99392f50e891fde361837d050225523afc0c701922cea13bc6410b3507c688e86ad0be609dc0f8908c8e57446c1ba421f818e) (q (ReplayFast.packedGroup 6 0x7842dd934b0d2e076c4c38a1f018e21c43ae8c6683b715349a586970b760bdc28481db082d14264ab8b8b094b1dbc3cb8870882f2e0468b8c0a85ef27b468b89b283c3270c5178b69057603ac06382e7017702ec2e541d780ea153412d81d7164e284c4d585bb06522a6c5a9844f01da2d348ed82db1005075e03a854d04b60c8c0f08333248a4d2c2fe86972572075c4c380c704760b440b382670f361e743c3873903ca0dd40e18a51089e281a0ebc54d26961a5c92285fd0b76075c06382f7089e038c96742f7818e0c8c656823b05a2059c13387950f3640ec3c3874505f207920ebc54d248a184c311859b0b762794227823b02ce16740eb41e1938628bc5d98c9103b7157416a80c7064603b42708c650ff6047c17b85090eaa1d5c3ad903b0ffe1d8c3cb883502a21294251814304c2099420b841d03b60784368867483cf16945d941d78a023c8a03ac25b00ea075c5448aa113fa29cc849853f0dbe1be415a87612076431c53e90cb156603b427087fa83af01d412d894703ce239c1a7894f0e92075c15d8b7a83af031c194874917da2dec2ae8347048a431c3b787630f2e075c3b581428e9314fc5248af91702158c1a380eb24be1d220f3c1e7128d253e6068a42928f2cfc5248b4683cf0d4c12d88e721960ccc95c81e717f2212c8338bf31d1e338a0f3c605113a02243b3878703cd239e6a78ba890cb1aec99646a98a12128a12dc25b0e4633045ff86a9171e296c60883550aba21944f88c571846158c1bf92c70e262d6432384610bee221c60e486586aa315c611856306fe1c4c4328b588d531c8c52d8723157208e43918cc117fe096c1a18ab9063e239c3558b59059e0d6c3dc876324463074227c6a9089e184c31186a30702166a473c3430e462ae418f89f105b2251c1ad425b8e462ae4585825b171e296c16188e684b71c8c52d872315722c2c12d89f105b2239e63882fa84b71c8c55c8b0b0386253c18f8cc117fe153412d8337185e0b7c60e853b18621d843c08147018620e4384816511cd30c63918c6f1615096e3918b0b129e2ae41a0831f16b2096c3918c711615075e063824503ad2c566248af1167e2c545bd82fb048a031c0eb87b8953730c4509430194860c0457848d3866e117c38488d321491aae2a682df0492317419b83550d5630e2211c1ef23e6108a473c5fd22651aa654d844f09561aa4324859a86ff239c3098623098a1184352837e91cf153498d8a9b11ce1aac324859e91331aa444c450d968e488c60242559366267c2f089aa83af1e5c3b1814702860984132850d03c2075c12a4c398d4a357c1c090a51872061c1284dc98c8e19241d14d7d8ab615746054d5f8a9a117c61c837c9aa72c6451a8b5298b332b451a8c589a332bfc2d28c04995b2c142d28c0a9907184c311837c98f70b646be4c67943e31ac52a4c5995a616945c04c31958a16945a34a4b8c46239a4f2c9e10b4a267a0e9c31f018e074a4d2c74512ad265e22f871292af2e2c63d8c0a929f08dc1178ab8928f1edc81d874512531c8c78c490f880e284a463c21903d21fd4419863915a62b146a98aff188610ac58246398c3e11c44b284eb0a2e231c12886410c71231e1908b19168e431481d87b7109920ce30f847106a6432c203896509d62d4c5628b470a2e43fc2ad83d50e2a0df431a85ab26a6251a3fbcdff217a3da23fac25303d208643fa91930fee20564b2854b04a613ac86483390c3e287c5288d19110a1e7404287eb03fa07fc0f785b9061e169c52a47f789d61a5c4b2854b0c3e1fdc400caff0bee2b4a3fbc31d0fee2e1c60290c50ede1d8c3cb87bb23aa4a523fbc5f72446253c5c047f584321e240f447df86fa36dc2dc90ee8f1325942a5825309d6432430f83391252432c87f837d037216ac2dc868903fa02b41ce8e1117ba212c5f146d9861a0a06189824d18b107a6140821903d21b643c48a7d14e627f447c8ab3219e1ed66218aac8f1308640f482810db232b45098089066e23e4322857b0e16295486785c50ba608e45288687044e134c05484ff1b911b6636c8a7d11f227f468b8ab28e1711c42bd92610a2e039a36cc25323260b9447c857b0472059c62281731e390a0610c8c3703d30864013828103d22b4c53286d9158a433c2158aff160a310c50346d995a6281c044889d0ec240ec51a8b050942221457f41e9850207a453e89fd0db229cc867842b155a310c55946d99a2e2acc2508aad24461d8481d90c5154d128623887de83d30a0462487f50e16022429f8c49143e070c117831f08e2284c19b90cf0856294452a86bf088a134c3c486350c82292c12887050bfa07a425086d90f011e268678a510856295426984450d7e070c117831f0e1e17f40f4878119061284525470f866e11c438487050a2e094431cc6390e1d12862ac83d503d21e043c487ff0f6a128420b83f28e1708bc56e870b08562be23fac22f04a61c2a3efc887121e169c23086a325ed1c2e8c987ee850311c4865840704ee06bc3858281160a2b144f28afe8e1729cc559861790962ab2140c4070c6d06be23884ab035e185c40a82808c6f0d041178637132e284a31bc63715ba2d1a31bc22f0682265a21ac435218910ae40089a4880f11c446390ff0d8e1fda10cc21917fe1c8c5d443018b4a2fb20e9c53f0112255c3b287990e72) (ReplayFast.packedGroup 6 0x342be804906ae086400684eb12ca1a5c28b854b24c201d44638b7b17e6310c6348bf908562cfa03ac00d09d611c430f881514260944320870e80a315f40064049801a15f48658357001a0864028816f06ae231c0244051835e101c05d8b3e80930d5c10c8a430fea243a006c075001a0cdc6598049001a01d4203842b219e29f455987b513f9012690b804900a22da4517800d066e01d421590cf17822eec3fb80991766026c571857b0c8a1c2c2e982268093022c08481e91486014402481e9001a01d4867842b17e6310c5fc408b801a01d4013805118f2313c18f90cf011629442158c631ae1022e21589a5223605d2028c075080e003690b8051001a04240458075088229cc5448dad09561a5c5568c69109629f48658ab281172a240f48aa080a3485c045807500a21314593800d021207a459f408ba42e014403a84c508de12945b48245145e00340289193064601d428481670a1a152c2ea808a8a1b0b9403a800d00a22ea40448b69068e464c2fe9227197a1f240e0808b89420ddc0458bc08a13003402884a508de28bc8c98ae316d201d427884a1178113c6122922d1765129603a8051001a11bc25284c5888212ae30e8471196612ac18286410e22171433f44a5821201d402481e91486345c2508bf888df01440d780748847028493d424f849e034c8e84051a42e014212ac22d03860ca42bf41f3848a095a028c07500a207cc58c8b4d04aa2b1447c8a1318862d4a12ad19314262c9c25282fa83e701448c9807503e609545dd8ae316d223e41228423178109560f9805100ea464c12a8a1f140e294412288f90846295212ac07504aa23e4400425580ea11c4006810904aa18742208dad19660bcc18281b9010a11bc5c38d17182d11be442884b171509560f480ba83e70c8c028919300ea070c0f98bbb145e2da434f853b019a0d1c122826504ae1e543ce808516761eac3f58ba90a2611bc30e844111d107ce8c9825482ff153430e844119660c142d38e490d11014603a8051164e284c2388c37158a08bc31b8b47167e23ac2208dad0c6a1312028c05102fe01d20f1c4e9173905fe61b90cb15fe212c582405184060034084807508e20d4c865827702fe18742208dad19661a5c0dc808503e6142c262863500a237745dd405185ae08bc1a081c30646059c0f187810f0a1e2c3cc90f904ce0264061805109fe04da262cd450b3506e664c840d03721c4a12ac2fb0f6e1ee481d87630a1a488c8628a5082ff02ec3fa8bbb1676377205dcbf310962fe2024cb6903d22dea006d217001a0124173899314e6031c54482cd14fa27f407580ba8093003403a817f164e26ac58c8255169a096c18f88f906d22b142fe861d045e012458a425585820c7c6b880eb142505fe0068c7905ce4424006825b00ea23e40bf41d381c6031c70f417f80ea003463c82e719420954627825b018e05fc70f861d06d2038a0bfc17f03a61784578417f95a62dec0e1822f02fd09564d98987159e0952252c7b7207643145a3425b98c613c2006c00d04b5112e29f9330835f11c413b81ae84b70bb4684807508e2432c13b81af01c6140470f8ecb23b6214c26980c713d1049644e88a507a1047e063811f024a1fea03ac07504b6485c5e344178d72211c057430196d228bc5d9855d01e21afc62a87a9100e2e7413ec4dd0895061e2d58f26824b1cf43aa4075824a096c544807504fa049412d8a8923420494539807504b62a244fe81870a9a1b7c1708a7d1a2e16ec5594187824a27f46468aa0824b04940c3807504b609f45174125830e01d4092923304b60864355837f16d22f0462190cf177504960c38075024a09f617186de830f061c1808a12830f01d40c391a104f90c0611d85dd05ba37e213ec25b04322c9c13e8b691a2e17dc5e08bbb09f2112444c85630b3e131436080fa84fb096c59381e704fa2eea16ed1851d7909f6227821883cf1a7c06692392445061e0928333069e2a6c18092b9216e17740b38e990c46338a0bac375113a2fca092c25b03ce2b8a03ac25b00ea049454489fd13260d3c8678aad019205d453e834701d6310c55985630e261aec16492ba82eb433c4c989fd05ba432c2808ab314d2138407682db1ce5049603a812502ea433c0c3898714a20dd406487650eb2319c2b1863f129d061e03a8175219e04940c3827d0ac618fc36f82b50652105c5248b811b2a3012180c8110601105e5bd8bf305ef03ac1648d7084fb01d40928175030e433c8d08c590e5634620edc4e110a5061e8678027136627a42a685bb109d05d6092807504b6270c5178b69068e03ac0ba8ae3030e2ea41bf8bb31afa26945e0877109c21afc83784a9072a2e720c3c25b1a9d05d612d81e7145d049603a880f00ea09241a9833704b6270c51781db17661694571837f178203b427083291a12200c5dd86ad121644746af861321d606740c382b304da05d413e812503c317a46bc41db84b6239a0ebce33239e040203ac25b00ea15340eb8a8913fa264c539863f26961544553869703b629f425290c683b7031c192854d26961a5c2dd8ab305a2076c532844f0c2d076e86282351c0a1dbc17e92a683af01d42a6825b03ae076c5938a1313562c6419985bb269603ac54d810316a6354c34b87710e6a0b242708c430d7e2d3437a8dc90cde195c73841db8a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141472d472b84a648bc0e74513899e458c12981cf245e14ba267c4cf0a260a7449a459b853a0e4a289c4cf02a6433c4f3829d0a6a350c2ab89d30ad220643b187210a25133e12981cf0aca1cac917839313ba18dc19b90cf216e153435e8613099e0dfc32485010e863bdc2cd865d0206396c07680eb17191cae39584f312691cae867837f13cd1c9e38d8d7a8e1f1c844fd470b839602841ec808f01050a0605182808e0b342c03946d18ba6131a08cceab0232250c0ca917f1d2d1af62c0858314951ab630088d88d334c845088d571c6a4dc2346c3b32005044608681108cff03246034675a5f2067232dc3290a6a051a31fcccd0c7e195432d90228c7f40ac33290248c731c844f745bb838a0cd445544398e3626da0e7cbcf039d075e3908a20839f1c940eb81cf06da25fc159c71b138e433c20389bf188626c20ebc1cf06da0dd439281d7053a1c6c1a485350e8a40ec40b855322c607c6277851483af16ec14e41cf91f60e4c0e7857d0c71073e47d836d06ea18dc86785650566073c4b4829d0a9a136c1a98337092a14040f88cab08721c24641861303ae1c42159d0cf092a040c2b289e70a02396c07680f10e4a26c20f8c4950aca279c28087431cb603b44b441cf86a6092419b84950aca1d0c64d854b223a10e42f98c2d039e3794007801502020acc22f8c8310620a6c0f842b39ca20004159849f0c163ada31cc145129918de3908dc48c3f02d4059806f081d17ee2ab90c5085a1db22e5c22d11d510c60388cec86db2f3c39285cb0a6210c41ba8a2d0aae1c6c5e290cf25da1f2c81d881706d9172e21885cb143910c63928430832741e40c944318bf6172c0a9843106ea187c31c88fd0ac618dc3b78763113a258c28a842910da240431a86c50d824b1c14f830f0d024b9c3b4463791fa18da31cd30d0c3e10ac28a85570852431481d881725be15a231bd0c50a29187e21589728c2f01848de45fb886210ac29745cb8b9610c41ba872522c614542ab90c52076205c8b185350e3613be2778569085a2e822eac1c3045a4882277c4ef1741172e21885bba2c614be392891088cf11042334447a18a1dbc3b1885511d510c61ba87270e423714392856513ba433c5de852f09ca111c2ab8df10862248a223c56513ba432c5b583370a9a15f485b86131be2337426790c518fa1dcc31a878d042d091e34c84470d7a091c346437586ea172c1ba8725242e2afa1bac375240617ec2ea85bb0bc2433c3928ae115be310c2038aca8bab17ec21585e08b771c9450143758b760dd44cc871b0e422b24563932f053916ee1ba8725157d0dd62ea83750e36485c4d1437586ea40dc14e932f1a6614d438d84f315ae2bf4075834704e210b457743759262433c14e85350afa15342dd934b0d2e1c845808a67160e337c1ba45d58baa17ee39289588bab17548b185e18e4a24222eac7251336051456d45cb8e362b222d2c58d2425167e38d8b5c8b2f1c6c3908b5c8aff1c6c4d745518e422ca206ec0dd1071148e38d8aaa8a2737bc4ec450d89b24c02233c0950c424c2c65f40bb8c3e021405d870486e3310444e414f81d6119c0a7820b040e4892019c441012a18841b88cbe805b00cc01680ae86cf0d0c1b34413848a0d149558412846b1b1c3618273046914261a491c289d719142bd88f90d0e1a0462290e3088218c21c3c549070d1296191853f11e20bf48b6446f88824b32225c645265a0d541b1913f061247748928224818301c409680c087af097c87a85b10d010c7e91391850d01096e7e581e484a303d49464237848a05f451a80f121a908d620690a9070a0f5a083c009000a041a089ce251c2e044c69041e99b2e4bcc1da8d8883b700ec1c641a79b42408c0d38f6682eb059c4fe4049800e208a006c00d0afa01248cc800c809305d40f481db009107ce68081c50c3e223427589650d4a146c14a85fb0d021a1412885c90152089a024c049021200344618c7905d607ca0f4c0490212076c68182eb03e605d421581e91d650846187895c83e7040c40541db82ea00340ed815d2096028c34141e983d208fc1198b0a83d32b8c11a8bc683b705d4124800d06720d4c2038d0103b632542cd837d22e2124c44f90ff0b86234c4a290d883b71474291899718bd074e08481da82eb00348cc817503a605d40248109001a23d412d41d382de00320bac1d302ea2b8c5d4804916d214fc08482e7164e031c19282450576051c3b08a2f01d63284108417583a605d40f481f3158908664bc852a83e7003431c8a1283d301245628b1916b20b0411b810905ce3aca0bac1d30092042417382cd001a0ce412d81750a961c246448c7d0d8a165c6de800083a707a40e9890f03a61e2400641e9801a074c02481f3021225942a580e303d107ce4198b3e83d3432c00689650a96012406381090a02336471241d383a628bc66181d383a62f1c5718ba906de2eca0e9c34300921c8c4948bff08962d620bac10901c6074c9618e1e81170fbc8cd87ba80eb13fc09c405180c604ea024c05100ea0124045800d0c3e0ce427589650a2e152c9309199145e2da45d98bbb15c6026c3fb8bc1085602ec0428b691776464c0f98b26817707f40ff85b9061e4b12045d217043101d6006802700920ce41ae8219035e11c4203861f17762c9c2758965219643fc3ef8bc08093) (ReplayFast.packedGroup 6 0x9c40ac835d06661e6c63082e1069e41740b3803f2302238a01fc12b0f360d74199830705c2417415582a90d7603a4115892b0e4e17a401f819682b304ac138834f19aa05645048ad51a2e0dd20acc34f20ba04ac0f0919902b1078650a8b1b058e03c451a86bf18b505661a7905d0256056419986df257210e421984d902ce3a5c09981e0887327fc7098a2082b321dc0ac870e8867056453f442d82ce070c37b8345048a0ae491586fd0f5d101e26d840684e31c94390827085df20643b487631642488c5d74271825637c40958ae51462136429a85fb173d08ae177922283eb1c5c847850882b30ae4115412b82b204ac8d0812b02b246fc0fa411f85aa047a0fac159025619e441e8309069a13ac2bd86450b8a314a095c159233205640fa812b09b60a74997842d06ea0bfc1a480ed0e8a1dc4837871b169609c459c442d82b207d409584db085a03b416a893c885b05640fa812b053a4cbc26d85530e9e293c216871b147907d690181ce8257056490b81590256493c5ed8c470a6a24b438d84d90bf62742095c12b188e15fc68b8438825714d40ac8363069e335421984d9023204ac09987c101e2139c0fa85fb1621139e38d8b76886708dc20bca0105fe321c69942ff8e36285a11bc1710092105a115c349046d06be066837b26ca462a0acc2ff086613bc39282b30aca125426c8159098a14040718e25131e031c2738b2282b31364159829d0a6a08ac4d38d1702b206bc4d844ef85fe0acc27785558e4a241a277c2ff0e860a74220843301da136c29a82b310c61fec2f087410af6191413b86c3095709cc34244338e4a0bfc2978433098a0a744bf443389b212542b28501086630dc15988ce886710cc14e89bf1096191a203c0ef12cd0bfe39282ff09de11c429a84071966187422091631b5a0c1418d84ab05e606e42aa808502921d8481d90c50eae2b7c4258374880f136429a8553045605640d7854b219e25943aa8569080e2d8468b8b1e880f433c0d7842916c6345c590422b8aa630dc930851712ca1d54115856882b3136429a855302b2101c2aa87690ad210a45d2884b163d15565d7884b164105660ac855516c1056626c8553101e136429a834701e2056217fc72509de154c29a843305fe49845138a290a2e136421489650ad21fa497e44338882458c2558a0d109628aa17fc4ef0a6a154c17f854b12ca27e4513889d09b21d8c40c85690866289217fc4ef0a6a12549768a27140628ac4258a0d05fe101c50c42ff94521afc2a9842907aa15a440b87a1131a0bfc44043efa3360fba277c72509de1104400857b0c8a14bc34386850b52183c1be88b5068e1faa400c5e10a5e14d424a8515100214342fd47eb946a1dc483780f1092a200428682710a291da640b881920761d8c862876889df1c944b985350aa61fac40883550af6191493084230a2a147c28b842907aa13bc4b189f7038a47fc1eb91dd0132036424684cd0ad22004995881689df227446287630c122064277481192e6178429785150aa613643fa47eb92e614d42a9849525da14bc40885e10c8a14542148569102e20644168763113a258c4fb91ff120e026491187eb11bd204624a92ed0aa61fd428a480f95961fd45b14755902e206481d8763146a1d52405d12d2132200e03080ae8d5326240a28a4484e3154c21683950d5209c2400c72523cd1fd62988ac28fd70e545cc46d98e422ef2323c1cf12f9169e2fe91ee8a9330ec32385a689cb1394591446d819a0dec23643d98c42119c04a84410a9242a405980b707b246ca2a4c621197e11bc04a8e0082c30d542dd8c9302c237842fe86250db2008482443878a920e1a3f0c325259109f62ac827c8a730ca4478446b8a7211aa3efc34119690a462c682908bab0d142ea47cb8a7634123e4c585191511be019846e8f6b04244a8479d921a33622ddc0910b751e6e198835c84ef162c13b479386ea2b120e7c253039d0ace12982b286db094c1b6414587be051214ec10905390dae1b587088f1304fc4474173872a22ea01fc6b9231e20ec0b88173108e00a401f80050b022a7a3c3c69d243101de41d8077244e1ae488146b38b621aca261c60909851e06191816724311db60d681ab1b2d1dae1a08a0a84c70b4c131476986ea488c56f424f81ea093a3aec9630ec6227448b475b848a0af48f245498282152232dc65b150a488c535465b913a196c5d280cd163d1d5e30e86450d0900fe01f91851c211d567a58b608a93152429583d9070d1d26226882a8e570f546a046d18aa61f82083c10709c6420404b440f8e16187c051840f240e006a251c52918a1106e19f8a22829b053420d84a28a2744d43688190899f168c34042b3839e0acc267919913ee0e4a267c72b05660cd412981cf038a159414e857d234a2772140c35519260cd404a82810b822352140c335038a025438585bb03fe2464140801a8567094c0e784cf0af61914289829d02a60acc3a1903721c63114318825d0d010ace12981cf099e498428b8513053a0cdc38485fd0e921d548d0872505651d560a989d5132223144ef4749853a260c4bd88c51309144e28984cf22c62f3c3a1c72510d51cf6622825c8233046475d451389e6144a30cc7930241144e3928513099e458c12981cf0aca1cac32288f90af625dc07684410d0a1864307837d0206)) (q (ReplayFast.packedGroup 6 0x2d6c5ab8b5d14ee110c2b080330ae22d0c5a889bb16722d2c41484be856f0adc15c8019001a0b4c179c0190672003445683390a8e1c24383861505e6039c891801685eb088405b42b9856e0ae43918a7485df00648e4800c8573006400682b905a713f48e442b9856e1c8c55a884b155d0ade00c925d001903f6490915d01f90ace159894b0dba3f3c370903285671a5c36986dd20521bb47e842ab896e25b20f1c01903c62eea154c0191512059c59342a380320b5c1698b26853b298c0ce42718032331a12fc0190e3a29720f9c0190e3a28ba0f8cbcb151a18145d641e19ed2413414441d780320c020e7c01915e906e699e86030c022a720b7c01902dd060e3018601150505fe3918a5e82df059c53e415380322eca0a8c343083505161a1876a823318d457b40fb8b920aba01fc2b7007d02ee3d3809385721de201fc31d21f9006600c8119017600fc0a280930b2e078407d87d90539051605d834f0032046482e92170b2d03ee00c8119007e1c845aa401981760d3c83b80bb06c602ec08c803f0032024c0b78144812748bc1b6401981760d3c08c924f2406112c8cc836106ea335429a830706360c2c17f82370692155c86c8145246a158c499859d0cf61c4c2d680fb081a02140478093029221ec3b0801902a1051601f871b16ad046608c836301750466129811902a60ba40a280bb2196060c3da8f53018e15f42a6876502fe4d2c3cc86970099060e01f8638828b432c0a2415382a6485c05d417f807e21620a9c0bb05c2046415a82530e1e0d3c122919906c2318418d81670a6a05142b187130d8a054c3f080c31256112427c80291112449486c910104be123a0a2c71b007e134208cc253028a04640b7d0cb05d1046605d921701760514927825311f248d48cc913f046e24cc32083070b0a046422082730d1216b42068085011e024c43d85350fc61d8481d81510132094c20b816f0aae1d4c0aa41518c3e24ec05a411981760d3c0a285630e2644fc185923511f2094c8cc8237249e161c07dc56521b219ec0a8811901f6159c74a81951d71054627c8133095e153c05a85f50a55051605d844b017600fc8cc92170a6a05140a8416f84a6321c20b90c50a45054601f860c828b05141298237007e321c20b85230bf62a4a0a2c71b25fd03ee75485671d5502ee39285650176277401f880d01f605142a8837f06d9051607d803f017620342b289dd129a18dc2ab872102a20db446190cf1be2337447f81ce81f700fc05d880d219618dc2ab80fb07261c842798cbb185503ee07d803f0176203486585630aca27743908c2b0bee1b642248369110e13e430981450c9613020a2c6230c26118207dc03f0176203486585630aca27742cd8721185617dc36c854b0892221c27c82ad0e0e1a8c1b582a281771c9401f80bb02de11c407d88f908560dd45908a0d12de43143b78763028a11042628cb31b5a15f430e830505e629ac29a8861037105162158b1f028a1fd425084e481f72c941b681f322c6433c3688a87174e4bb40e78bb0817700fc07d8471030605fc0c190cb0ac623e40a284a104a625bc0eb832505de02ec3b0903b03e22d8c2fb8bae83e34c3486288cd1b7e2b6a05dd30d0cb6052419c80ba83af28642fb8a2a8307060c2628bb9145a488c2fb876116ce40ec61b87d483072e9c29886d1176210a40c1854b12ca2a1c28681ce83074bb42cc8bb881f7094c01f897711f2432c2f088b5048a0d140c18535064a03ec3a0874322da3d4c0b287630e7232fc40c896303860c0c37b851103e103ee29a8183007e25dc47c85e10a5e00fc4bb856304a61454862876f0ec6488c7e6895f0186112427c848b105643d407d896c830700fc4bb88f90bc225cc29783250a2a4b8c2b1842910da240486286350d8a1b043b792c70ec61d74182830f02920a7c81c416f8aaa25dc47c836c809708e4025816705f214e20a9d1e31f9905160a989c1028a2e9a0acc2fb05ea1eda095c32702b100fe390816f007e04ac0c182710566075a138c16f007e04ac91981d7a342165a0c1c16f025615944ee81510566433c09581d709b200fc2b289dd02de05440b08cdd066e37c42a98637039e253435e854d0d561c1c61586a5068e03c41c088650e9905463928b28829b0cb437b80ed088a032468693330ec240ec3ff898d029a05420b7c721007e05bc0958495030618ec8d08535025624d420388768457212c4f54183807e04ac92791a10e1e345c43b416f8e4204ac01f86370aca27742a98df11a2e30ac0b78cdd0306113c4a684d9039d060e6f8856513ba0d542a984d9039e25342a681d71b5e1a5c38187070c46320c24187130702147c0c141d78e4a1b620e7c53506e100fe01f81cf04e204ac0eb822b06660aa41ba81e1053a15f485b8c830c5618d43908a1514ea172c5a442a98e4204ac138803f0456125429a863b05520aac203c0ed043d0aae0958271007e08ac24a82a90c7614d44d089e30bf6273a154c9890d523d4c063857d0a9a1d94675934b0f321f0a115c03f039e04ac49a89310b2e14d4431887683af00fc0e7812b03ae0dd40f0872109b614d450a8b490bf62cda0f0c7211359075e01f812b04563d4c06381e10eca1d6470581d68457350c68b8df683c314d42034159845a10b201fc72104e204ac1a7905d02b20d74199859f0256) (ReplayFast.packedGroup 6 0xd0c3b0876720761f74862815523de2b1c04c85fd01f90fbe3098b29087218744d680130abe0fc448f8b4f16822d24044889d07de2cda30ec439021218745aa855f07e2247c5a780e3168203240448da916822d3c59b9115127118763098b29068610e43a2876f0ec6227444d8b408c274664306c43907a615840d29141123e2d742a1862f10d228fc5a74019803231ca0bac01902e9003600c800c804f006401345fb80322cea2fac0192579178600c8c628b97006487245c98032464a2cfc0191a11166e00c8cb68877006421d45998032261a2cbc0191325162600c8a648b0f0064503457f8032267a2bec019161915a600c8c288acf006460045658032305a2abc01915a5155600c8b188aa700645bd455180322dca2a7c01916d1153600c8b908a9700645ee4539803227a229ac019177514c600c8c1e8a5f0064559452d8032302a291c01917c5145600c8bf88a1b00645e044f38032308a278c019184913be00c8a3889d7006452144e78032284a272c019145d136e00c8a5a89b300644e144d180322f22262c0191751130600c8b9c897f00645e344a1803229ca24ec019167d122e00c89aa88e300645a6446d80322d4a227c019164d10e600c8b58886700645ad442f803227b2216c019136510a600c89f0883700644f944178032273220ac01914f9104e00c8aba880f00644fe43d180322a9a1d2c01915410e4e00c8a888723006455c437f8032304a1bac01918210dc600c8b8086db0064578436b80322c121a2c01916150cee00c8ae2863f00645ff431b80323072181c019171d0c0600c89e085ff00645a342fb8032297217ac01917d10b4e00c8bd4859f00645e642b980322cd2158c01915d508d600c8a9483e321fc2bb41dd838a4a7482c417380322f2451981dd02e62f1427d89c709ee2efc26690cb176e2db42ae83470192256a0b9ca3317424d0c5db8019046a271c07681731796156c0ee8bc91a8e07c457388090eee142211ac17305622f2a0a5cca7029505ce00c8ba1176e10bc1ca81dd179208d42ed84fd177e12542669329087e2eb417c837b15ce05cc16787d3105a0f4211ac019138e03b42ad81dd17422f245db839503e2201440487370eee142457382cf07a2158448f8bac83e300642668bc909521aec35f811b16d907765d081dd178a13740f88bcb174217a42ed8ef483e300648e28bc883bb00645e4855f174208d45df857303ba13a40f841dd974208d45df84e900322f242bb855f0ae60ae45d040fd83ba071405780fd19a10b3e00c8bc90c6a010211ac01907e22f220fac55d03e905ce217817283e300645e485450a860e441bc8bad0716445485892ef006207f454681f10112110c6eb8d15079608d20f8c019179215145d68a8d03e202246ec42b980322f242218bcb0a862efc2a28bad06f63e0433786690cba3fb47f78ff1056f16a48ab42b180322f242218561241e48742b8852d175a2efc222801917422f246a38ae70ab612545db882907aa026c213839519fa1ef211acfe3222a37520f7c32120ae34420f6c35522f107761828bd2835f016c1d241598b1207740ef8dc080fb006400981af15122b8c517800d17921bdc5e08b2700fa2da48c982b680fb006400689dd04ee0064009800d035e0cec0ac8ba900322c9c0068bc90d3a06bc5448325178201f45dd81e183de03343fe873b0f2101f600c844117660d4c593800d17921a745718a89038628bc1a486f7049e187c8a682a3055208dc0f0822d0f5e32e474a8415048601f479241e180322a2457182a9046e0ac20acc019002628bc0ac8ae2835f00645718a2f164e2f040d78b69232613c20d7c019001a277400c81591752110411a846682b300645938bc1001a2f2434e8bb307aa026c2ad85410dee2e741ca84dd084e10843f287e70fda1ec439a87770a12127415185df0de90516078903b0f420782036c0ad2509004e00c81450026003438e8c2480270514009856102b249648e4806d087e133427e81af0e462fec60c8be52316471c23641af96aa2d145248b3c82b306bc0ac8d470e3a07b20acc2cf0e3a29640ac8b08835f1c745ab41458026049400c800d028a06bc0e889dd0c8a0c7c11c92b6856f1afc0788412835f0064167800d0e3a297458684351825051600c929e824b1c8c00982b7028a1c740928a5f24b2472421f84cd09fa291451d8a530a7e06ba092c5611096345c8f48c21171249641a9843f0e2a301c5fa8bdf0c6a04920a2c5610886351c90e806d0ae21c740a282b8835f11140d742b9859e212c5818dab17ed01860308850856f158438e82b70a8e49648e4806d084a10fc27e88e1142a2d245a08b37169e156c1ea853f01120dec2228ca50f8d0ade5ae8a171a8e48745648b4315ba2d2a009c72305720adc16980190e3a309c6128ab7088615842b88033181e18cc60d89bb17ce2ff434f801285a7006415c82b70e3a0bd46148abb05a6297211ac3530c42025411a8c990e250b4e00c884b183e345c5c8824f0ab60d0c0198c0117d20b4c2128c1307aa0e5417c8b0d038a0ddc04c909115a10b4e00c835305a62c3460982f98ab643141ea8395084e026c84842f58e3a0ae415b82f50ac2212c6e98c2085eb110c2b08571243a110c414884b17ee2f844598c0885a719140e291dd0846006c03882f485731c8c00c82b70e3a))) (q (q (ReplayFast.packedGroup 6 0x1dc2098331038a1c6c34190ab0526418c1c08cfb11a901de2b48433056a074411d816703ce1294298856700ee37e23a1cebd0e8619a477e46539f4e194c7d44743869a41dc21f844315e51cee2a3800c8e730c2441e472786c60b842bd91bf0c1b183438c84288c1b0ad46ed860d018e1a7435c460d8e32183235cc32d19f21d943cc8719011617d4133417182e21ae401780b68e4b09b403947218b4a442a131c5f504c505660ac8dc68e370d448e6404784920d4441c8279208e4b6c02386a710251c5e47c84f106420d9a387c86f0dff122401d903e8d532dd45cf8bdf067e07ba258c56d09611a367d98fbb075a35da338c7972431197e15c869d05e911c606484708cb7113c2a785f70a6918a65cd855b01da4cca2e7c3c70762367a1e3c1e909a60f1c1d78d8c89a70f2c1e4868c83d307a497983cd076e3fea24cc5ed002d0116175804505d9125e1a9899488af125c24c8e8681e7115c9388cf701e50f9e72f83e71a7d0196032865a87cf042c714416b86fa173a06ec33502d6037208bcfb71f860f9c6e84113927e03ac520410f8226043c08581171cb5043e69d810f1a49014e0298c1888d716dc37f44638e32007a22bd27108ae0efc1d38d8c88af36041d98fda87b7014c5f243838e461c5a1aec5ed22ca005a18fc33b0a6a143427287ad0a9d07d65cf8b9515b22e5c0fa8a2485f3026c8d185088457026c0a94219862e08620f0c51b2255072600988b6803b0074914408d801a2772041c1c7011a020c1ed8628828f01bc03880ad015622a4218412585aa319208fc0c7266502e63e78cca803f0c7c05c8bab12e21aec0d28c03003e009c522812501161efc3b087a119922df48658bfb0ab603b408f4125803e009c18f80b9175629140d28c03065a0f4c8a090370a862df417b8bf48173007c013831f024a133405c8bf509ee2fec16c8a45028e258205cc4570172007c01383212196291417b8b7c824b0c7c8e48124828f1c743388c028173014c5fd401f828e007c0e48c02803f0c7c05c8bab003e014c36f8bfa839302e438e8baa828f02e40a38baa817302e4901808a828f0c7c05c808b06a626f409240b984a6051c18f8bab1bda0c7c5d58561231202e45be835d06622a8c9238c030d3a07845fd40b997f6291418f8c550f52201c6ff80b917e9051e1ab8013063e13ec2af871d12d6300a00fcbab16fa051c045871d18060c7c5228d17003e2fea0a3cbab219e049638e8c028237158418781c5039223248bc40538b36014c24a85610456051c09283831886046c4de891f06a60d545be8b8305f22b5208dc38300a6051c6218495024a08ac44d871d1726300c16f811b06f64c2476286e70de2217c76f4383828e014c24a812504561c3c2b089bd123e0d5423541478456014c24a8503028e118c06480c70e3a022c61089bd07060d5421f846b96022fd417c8c0688c7125428185612402009a115c0530686197c1908147045627ac07680c70e3a022c61089bd06a60d545c48b010d7e118a115cc43109603244da808b06a626f44e24147864231ec4f5822b1886134c29d808b136a051c1a98765137a1fe423589f48cbf014c24a812517be310c5ba8353137a495a029c59b0cbe294c2698445092a04942b0871d14be151c36e8337123e1a5c3848a3b149a29142fe80528cbf166c4c48a5309c21aa468880c90cbe212c3b2835301161fe44de846b14bd1c5e38e8a5e8e1f1c74610459b801a166a381c00d0e3a15a2376c00d0ad1047e270811e8dc3151c8e546df8abe13ec4b546dd8a8e254a36cc0db09fd1b4e3698d591ad51b4e6bf83c3076e3df2368d2b10da23e341e68f8e8da30edc1dc8f9e8d8b374c5cc46c18d7e148a35ed2ef11b91aae5f783f68d530c844ba46a38e3205ca288c00d082503de2218a8a81a703dc0699248807f03ac01f89a90f6e144482d4051999e01440c841b983722ac234fc541120919c606390cf011504561b98d25022a385a32fc0ed01de288232dcc75186a042c642464b89a614e2323c245018e4a42026c0c70eca1e6434e804c8c770bfc273809b0f2512ae22084aa8c73104c38e83928c6f16b42d9868880470cd418c8903004602442ba443599f210d2311c2c70a9d187e358910a8c3b0cec0be854e8c27246c48e865f0ce240ba2d3c09924a516562ca8f17033e35322bac30719c9030609380c088bb1c742b34459a18a0dfa21cc06f031d10d66dc856687df10d41bf4397867643140a94369812a1884220840c855b133419b87070d2e1c242fe82ad034a2ed45de8bab178611145cf805387aa14dc1bd842700a50ab619b87070d2e1c242fe855f09f6009c2ba842507a62ed45de8bab173e14dc1bd91ef1c061f6a100c3d32281022e0458a1481fb156c07687c4803f11242a3855f003e0da4443852b0be20ab423083a3002e1734100408b8c262ca41a183ef14ea022c4d680fd16aa1d143b8906f169203b421c8b370e3a09f45ae86bf03762c6a07ec43907e21c741798b5c81170fbc53a8613165210e4009855f07e213ec48f8b4f0aee15cc5a0853b169210942a3855d07aa2cdc5ae837b0dee022c042861d1b7211641cb87b30eee1f5c2d380fc88b3116422e8ed704d63be207ecb490aba10e43098b29002613ec1a190c502aa2b1c04c80fc8c3b2d242ae84250872184c594801309f6) (ReplayFast.packedGroup 6 0xc241a880d72242411c02392db0d4e0a540a440d9815604d409d80d909fd05262e985c520c610420a1c0c10e3a0cea060c0830a8246642c481430aae091412980c10d3a0c9c37b878102ce1e5448287a10bfa18241b6844108de161c3428689068e31543d7836b03aa061c49941438b0e432c927836b0a8215fc07684e1043d047e21884510701020e38c808c80cf186c0b686af2225008e08f829302c20a044fb806700462fc40a48ba28047019c08f82930b760d546498de1038a0584140833513ee020c011871b20fe0774042853f028605cc0a88c15170a0c8411f82bf1be5050e033811f052627dc38c871d1769019e08f82930b760d546498de1038a088c0b08281066a27dc041802300c6019c38d8d0b20fe07740428649028615040bd83d50b7a1d9c3ee86ad04c217f40fd816d0bc623dc12b82eb0e65095e19a8d5b04ae30d427e84fb213a312c1ed42618a8216f43b387dd112a0fca12bc0b5084a0fcc3e885fd0c0207ec5cf90af1c2105ee14089f708c6050a0a4c71f003d050e0a4855d023e0a4c2dd8355192637840e2822302c20a0419a89f70106008c031871b1a1641fc0ee808502e60544190817b18062dfc11f82bf06b61edc3dc903b0ec6431c51a8143004e2ff406184fb026d05ee0a48161023e0a4c0b9855d0ac20d540e285bb192637841118281066a27dc041802300c6019c38d907f03ba021429f87bb0ec21d9c81d87dd02f62e4c8638a35004e309c27d817f995246d20bdc16106aa07142dd8c931bc20a0419a89f720fe0774042864911b217f40fd816d0bc6216c47b4149823e0a4c0b089f7029205fc0b9414993ee047c14981610e320e0c518411f8b760d546498de1038a088c0b08281066a27dc04180230e3641fc0ee808502f602344ee9233262e009c15a811f0e320dfa08fc11f0e320bea08fc55d023e1c642a6411f868e03ac863876f0ee21d8c3d285bd0512159c178853f0291008e3418022823b17ec2624109864a0c8422740d38e7e235c40f40c18aae0af43c94029801a00a404680930a9a23e427886bf05f603c451a877120de0302049c4d105f615f42a68321109a047c3db4029801a1534084841b240610cc01484f10d7e024c3d4880705f603c4060c11d05e9024e2a68c5505f500a600681090836480c04680c10f0a00a435d834f24d100a6219854d2332104c0b382bd048a0c8c04987a30f2e1e0413086970b96030c27c8449091e00a4246882b0a2e159c444808909f2466420989130afa0d3441e83070612034c85f86e51bc200dc6e140938a9a024c225857c81830034084841b0a9a480c219919908260d8c0b382fb068e0af412283230f321e943c082610d2e172c06184f90892123428b88890d9e024c145828d018215f40bd80e9044e456c8de40c1857a0914049828d0afa03a441e80a1026e0c1c060414f81020c6208ec27d06fd0426084800d05f50426084800d0a9a2f3c006843305760914075834706fe031c192855d023a431c3b787710f2e1e943238199051104260468109001a15340b982c1029e27dc38b82390825053e0068173064200340b9857d029e055e3db87de829f003408fd03b08b1042600681730a9a0b0419f8109011a10cc122831d05ce345c27888f90afa00fc650814e81770fbc209408d8dda0cc418180bb0852136c0758347011a0dd42ae811e811b022c5e7808c8177003405d8157246a27720abc157068a166c26d83310606022c1228569056a13cc916837482af02ec2cd84db0b9e30ec1aa85310e72089205dc5690e0612fc376859b01161a7419383310606091405d84d709b60dd42ae83470c920d542b185cf0dee0ad441e91bf06120e442fa826304461a7c3d787950132028c0ec903b04ae055c18d80e909f2358a2cdc00d0c1a15a226bc00d0ad2183427980bb0b9e15a415a83310606022c0e084bf0b36135c2d384da8b370cc4181808b0dda1a74193824504c61e543d08c5509b507061ab8012828b09143d78781038205143ca40bb868a18d400685690b361aec05d808b0c1b0b8c4ee40bb84a615a4198830305ca02ec8cc83908b370d143768569056a0cc418184db0b36158c1ba84f301361c7492984bf05c6022a2cdc713069e166a2e7c6ed0b9e1c7425f45cf8662173c8ef856922a218aa2e7c17b0dda00342b482b506620c0c1aa84db068e173c2b189dd05c646fc389808b07221aec122869d0f02494414545cf89e6173c0bd86ed001a15a415a83310606277435f82e3237e0a3c045832d0bea1e8c34e86708b9f0cc418180f109b5166e38184be86630cc42b4c363011914c625f834309e61bb404580130a824cc421444d385aa022a198c59b097e0b84214800d066240dc04543318ad21a7416a825306960d8419880c70d71129640e824a878f43140639136870301bc06041e983d20f1c26985cf1b150a4e14984430bd20f4c2ee874285270d8c1a68293229646fc03b81710aee04cc05a8d47008217a442190d885a300c43824113822624fc5bc4293869a30f403bc34d03ce0d84184807706c60a6c111924f0d92351c0f885e9015604c20f3c3630cf246fc927860d1bb60034219883d0662104c0f38df90cf215a20f3c83d066200346ed843300ee46148c7884702620a9c14d813508360b441b9407792e20034393867906c60b8420d8ddb069a)) (q (ReplayFast.packedGroup 6 0x2cb20b8c1eb004e226c041412381be020c0f58981022a28f43df87cd141e28dc2a18293241e40dc6894115834a020a06fc083034a1d8481d808301be150c08a87190401045651e8bd9010600fc86281ca81bf045406f87650eb20d3c0918b3917c20cbc81b84ed06be054415a81708247048c46580828247020c08a87650eb207ac2bb84cd0a06432c0a882c9024605c651e8be101d64c1a091c115010607ac2bb8503219605441648971097612dc35d80df0e32048c5e78a0e82471d843d0903b218e03ac2ae8e571cb210ec147411583d626043b0903b02e1037e04187650eb2045406f81a50245037e08a80df03d6150438c89cf17ca0b5427089551475048e0f589d117ce138445880ed14790456041855f01be0c943b2879903d604540a88245057a17dc0ea812310e209944e789cb01861c6427b9105089241f441389d08247020c2fb812283ab05440f5802710e2048e34b869d112e0fc45f041158106037c12981eb022a1a2c07185e91c4e1b5c37180011c561b2c86486330666151c073411587e2020a06fc08303aa0fc406f8761207607ac0918115130205c604181eb05262724862899c82470d2c04182530526110c902817115d2321c5494115818e045419287650e6a1e643ac80830d3a0b542708267024625c435d81b30de9075612981eb01c61a2c08a86fb0c661a74715411581be0d2c83b87612076020c51e8d4703a9037e0f28151048a0c9412987650f32020c0f582bd0bee037c345811517c1037e0f281510106094c3b287990eb21d843d081eb0a86079c01380c710e231ac34b889717ce157c81f86ff0e1e037c2c1878883cf4cbc21e9105147a31545f341e582a2020c3b2879903d61a7443881219136009a041c083057207ac20b800d05ea1efc3b287990242054432f8870824307ac20b80830572003417a87bf0ec240ec0f390cb056213bc96885228107020c81b815109de0d1c0f5841701d619340148541065a487c169855d218e1dbc3b88783108a1d643d2821f02d21b943678121051a0a3c1e782fd033e066415881e5194608d210fc0830c9a40dc0148151065e13bc0f5841705a61574863876f0ec616f404287710f4a0d1c075933301860cb417b854b0bfa087c11a89f700ce07fc15882110d820b1210fc5fd0106193481b802902a20cbc27781eb082e0b4c2ae90c70ede1d8c2de8085065a0d3c17b854b068e1bdc0e8889d03b20b3c3978441048642a464c92610945020e006808305e907ae9018229043e13ec36f83f103d618cc2c78ef90dde17a47804229a49e08a40f5821f02a247a40d285f717be1c645f04229a40607ac59b822f248e08a2117cb33141e087c0a88c4323d22cc2114c719167107ae0f582292332480c53641eb843e094c0f583f10dbe13ec92a86330aee3be43778f010cf60fda0f5c229043e08bc8cc81eb152108be2fb884b02a2206c549422983a2087c1b182e105c608a46d8821e845315844b8834f1a8e47e4622825d2581087e00682f509de020c9278151068e0b1c00682f50dee087c19492030572197c0b382450f5e112c114421fa33208d20abc89b0981012e33486611d7900fe3918157043e496410f8157007e151c22183db009646d44e7404b843e00fc22183db21960544161822f06ae1aa201fc157045e012c10f85611ba6433c8228261084a110c21f8aed139e022c51d801f17ae0c741b3803f1202098c5f24261843e49640abc157045e087c130871d15322fac90e8bd105ae1fba0abc22f24ae087c221827d02ae119c013828905b207bc130c34104c1055e10f844304fa0a2429d84671d7232741908281238a26ec27d871d1d6a2f9c5e88bd907c226340ab42898e3a2f8213ed143043d08be117804b046609f2140c04b04fb1c74577426180960d0c50242578c2218f4342422f845e496410f422f8096087c2128443087e2bb400f8bd7045e158454b82570a8e0ce40dd870902a228ec3128615120211841ed8be5219e345c0454257843e110c92b404b8e46095c10f8261087e09f41aa8d4717d6007c4de804b011509f61308425043e351c12b871f0a8210fc00f8bd70c122274044919c84c31c7413042638d920542130c723043e351c92c8bea84af095c10f8d4706aa0fd4391925684af087c6a38723152d08fe38e8723005108a60e182b0843f003438e82f483ab075457741eb89fa47120ead0c517b1072e57782931741061e5ca8b9b18ee2e5a08acd5d112d043e087802682230dcc0888114830b14842b9417b82f6122c066853882f7031c2384161a0f638220a8c16116ee054438e8b5e82c305845ba8a1b0aa22dc42b0891f16de0dbc56688ad0672292453d4161a4ba15420a8c55102a206945bb41518aa20a4c566815116de286c1a4834f2332452c53d81eb1625054644d855082930e349a4838a81b31a2c67c8b3880c719b47d3404780c6428c843932d2451004e322801305be0d442118047030a035c06c824906a208a418481cd208e219a009c4250882079c0a4801281b31c4414d82a701b10526023818506a215ec32291ff05360a9c21180d8808f0d44023864520c5011e1a88d6103ce1104212804705be004e006801309a2054c2628393089e0474395404783960c4c0f3800d0e6238348b084310036011c151801319fe0aa48c285e4808f0c4c39881cd0396) (q (ReplayFast.packedGroup 6 0x43406980a104d223540b2810d02a60ad4034833b0c3a06f43bf903b218a1392050c335001a080406a8f4f03c6187c0cd4093847e0b94049806f00e2049c099854f09ca0434069811b013202846f08163023e035428687f70a69046e0468645044d034e8aa86270a2644d4069850c81270ad403480930a9e0e4c19d861d045a04340df877f0f16046c2ea42bf8c9a0afa049c00d0e3a024a15fc71d005100fe1e1803e85770f1401f42b9878200fa15bc427007d0ac6274803e855b0efc01f4295877a00fa148c4df007d0a3e26e803e851b0ee401f428b876e00fa144c3b5007d0a161d9803e85030ec401f427d875e00fa137c3ad007d099e1d5803e84cb0ea401f4263874e00fa130c3cd007d096e1e5803e821b177c01f40d3821a034a12cc55d05f103de07b839284a7445435e42438cee0ada11dc5930f9108e62d690dc846b1b74006422f937a0032115c73b26350866195825a842f00fc36990b10da1072e1dd803e8377050c3c94171a18a085c1e8415d847208cc2c4411b84561392088c05d24d9043622b8e85093e40a2082c3c9007d0386220843f011b05c404640d39cfa400c24d900e817b17e429540918a52298a036c4d109ca16f4022d11b072d00b6309891d0ca6247432c86631f5d0056006873b005a0054896855f0ae600340fa802d002a0e842c0858d225a016c05685c1087e1cec19c84b309f613dc38389790d6e335c0394015867200340fa843f005a00fc39d82ef0ad61c243838625002a13f403685df008901b6037807100da1adc10c8453114d0116006802d06720bbc39d8707002a04cc27e91a90bd202f40fa800d05de0ce439d91a9005a00542f4843f2332024438486150c4a04cc27e81290e0e1a9475e8ed91cba0d64156887908be227c15782850001005619c873b05de1c1c0168015090244c48a2401586721cec00691a903ea10fc01680ad05de15ac38387090c2a17a401380910b8200fc069847508f613dc10c83dd045e005402280e1021a1cfa070c33903ea1cec00682ef0e0e00b421f856b01a611d410c822f235217a4048803f0e7e00340fa80d3087e433c013803f2352176c26940d386721cec00691a903ea10fc01682ef0e0e1c2430a85e9004e140c0698111020a0b6c0704105804e0414086ce27021a3972088c00d03ea10fc39d833905de1c2430a856b0f1200b40dd8ce8820b009c05580bd045e0c3c48a8eff1c4e37ac7738879083a19fa070c43f0ad6140c2f480bd045e086425786d70001034e00681f50e760ce48d4802d0e0e17a40559199007e07140ae822f029a034a05ec0d3007d015e02b8724812300c40e5404580ae0402016c00d005a472201cc13d020a009a016c02d007200340fa843f0e760ce42b587090e0e17f430a802100fe14ac23d90d1017e115405e81350222009a016c039001a07d421f873b0672157c02284fb09ee1c2401385fd0c2a00843c4807f0962044401680e0808b1b8400640398e760ce4383800d0ac20112016c039012200b2087c137021d0116022896b0019011600681f5087e1cec19c856b0e1217f430a802100fe0114295407f84b20f7403f80ae808b00348d481f502361cec19c87090bfa008421f88a1233200fc23a869105e621241378291008a13ec1ae85e91ee2177c2ca422f815a0d940fc422980120044039421f8bb600fa100c221126d07d692c800c83d715dc006414b829600fa0f4c01500220292048c091213e01220f3c1e70cde19b47b941e79f8219cc7bb41e5946203b45e1405380a62ef20eac3e9193d072e410846b0719069684e907b07f242520b8c64d001a05c44ee41878b6643720b8c719179e00342ee8433233214446fc823b05b9055e1ca803e818303042be41518f3a141c31980e30b9605ec725414d85b60b5c16389b082971a349378d7307663ec2035c06b007d04960f4803e8247045c6e583e51b9903ce079803e822b1a6401f40ef86f600fa06fc4a90a1e129a041c7830ec6052a033c4f5007f00fc04184c101be019c5cd80ef220a110c8eb40ef810600fc5cc80df17420cb40778151022a26e417b8a24822b020c01f80671736037c26084fb23d903be041803f022a019e01f8083144a00fc0418b970ab21304077812307be125406f8ba10a82158409289b909c203b40a68b9902ae2b640fa90c50692218c3b78629163a21743b180c30c7a22744eb80671501055e01f80830982037c0ab4125807e020c26080df024a2b640abcd4723ad049601f8083172e156409183df092a037c5d086f7098215848628777030e1b12077c151010600fc35f812513721384512803f0106037c5d0854101de259c58e8123146a1dbc3b887630f4a22745408023058a2b62092c083007e037c5d084c10ac228946218b990ae21c648f54123807e020c0ab8b9481bf00fc04180df172a14fc2608123219e2c7409284cd09fa13dc4dc8b9b05aa25545124123807e020c5cc817102462c720b8c125007e020c06f84c1137a0d541a98151144a310c5cd84fb085626e407581f4824b00fc04191c90981048e01f80830bee212c0a88115a1962e6a06fc03f02ae020e08a808281b3031c092408382e2037c06c87bf0df214fc5e8922317c20b540638123010600fc0e58349117e31945f340d9979e048c06f808303d603642a1829315822cbc44d820106de) (ReplayFast.packedGroup 6 0x45c0ea812281fb160c1c283dc81d305cc0c18a8b0c06130c00f40d381a61c4a064c0c701922d4206ecd3b051234da068cd3d05ea34ea061d115110602da048c2b301223b6404ac2631dcd024614a82811da5020e7638ec504ce3b3203ac15d067608b41c9401d837615f2001c019010601d40068045012200341a9808d04e2097c86582770382092416f8335053e43143b78763086a030c823801d00064292048c45d04e2097c31c83ed15ba0dfa00ec2df06a60244363818904a20072048c353190239bc001c2cb0d8609241a9837d000618f4048401d866a0b7c12481e3031e1a0c00e858d038e229c06b80dd18fd011604182d7008901d60418019012a1c2c86581c104920b7c39880d7011a110403a40958032020c0688095011a432c22088ef0c420da40e08c990c6e0b7c0b540d1810600641a9808d219609dc0e082df01a239bc64090a481a3023406c863d05be110413b90cb0d860df413986370d12467c20690f70b5e023c06880db02ba10c427f81051ee9036613b84830d8612aa041c0190106432c03e82a30089020e041808c80eb103c12780f500e9020e041864504ee15ec36184ab03ad020e00c84e5104a14342ad833b011a054c04d80830726036405dc7730e6e0f6426283d50175036600c882505be0d4c28480e91cde092c66980d88107054c04682770676006441282df09ca020c28480e9049610e406cc1350db204ea041c019067613940a9809b011a1dcc3c680d9045a1dcc3c6876f0386074413b84e506920b7c00684d10a820cb437b83530106060410d86970d8618d425581be81b30744272833b02a6026c0468349010a04742208119037902ee15b8157084100662cf8019008b0034046827724c215ec32285210d8612ac0eb825f0686011416591ff053a2a3c34280a91249011622e93050e3a104a00cc59f008a006400684d08033011405d8019001a10ca00cc04505a6006400682fb21960364278404581761c7426c84e5089e01143df40bb811a047c00680fd04e2097c38e80ba823f03f400684d9023e131422084e521960e5c036850d0ee2021407684e10eb2186208fc5fb00d903f618e84e5001a0c74268833b09b20cd412483530692432c13b806d0a1a021407e85c114de14d464a811e863b00341388321001a1c7420d82fb001a432c278823306cd0a460ab829101bd0c6e7e08fb304ce3eea15cc2b904ca4022181c57b0c8a1a1434385a904b9075e0068173098a054c1ea81d707260adc6e741d7801a05cc47c850d0af619141aa90630046075c14d844f07ae1a741518ece82f718cc0bd80e31c950ace7718ed504ce3bba153c2a705650c06090808d060615fc1a783012296122a180c319085a0c042178245057a48b42cc4303869a0c642168303060210bc2bd86450b32040c2f0914b0836009c24583d70d3a1d6c744841908823a0a18cd199011a40dc2cb848b004e11bc0b38e8d045a01dc2bf4303804e4cbc04642fd895e311217cc30510810a7e38e837e853b0a7c14e42f5857234d2177cd8704c6364a16ecfeb200209bc6ce407b80f60b72171c2e305dd0bce6c882631b350bc64eb863d10b9075e0eb844e85df34d469e82671a6d0abe8ac82ae818303043c942e385c63b641378ee685c70a3415d8ed285bb0fec1ee4105820a35a41458f8a820b09f40828d6685a7003420d42cf8abe4252157c485055d0b1622185e8858300141c74283a25a24bc05a4269874a1c8c00f871d24ba2a9211fc34901b108765b580eb14610226304853d043a190c044421d865249020f1c353049212920dfc393098a047481a41bd84ee21742418c990d8609ca0cdc3930a9e139419d80db02a6026c2ea878f0eea3da4284850d01d2158c27c8dfb08920e1c43e8136832b0b5c311412d8e3a0c7a08fc37d0ce90226044860907e5035627d81c081a711a438a409f813e17a409980930aee047c0188093026604b403780d3015a220c1c6909d02be1604292844d086203540c790d8823f047c04f85e8823f047c099912d02ff05fc7738ef504ca3b620c2c0310291027e04f809282ff05fc14482b91da505fe77282671dad05966a38afc82c7118c5d6415f8a864782093c28104ce3fa208fc133024e024c2af811f206205fa08fc133024e024c45791b48237146c0c240d59bc21ba2069c093026648f2049c0932196034c04982df001a01bc099810d023618cc2e59027043a17a4887823901aa401c7f98cc504c6004c80a411b81260b7c170824f086201f41a884230c8a0232069c09305c20b7c14781c10a19024e099800d0126466417188470142034c31985cb021a046c813862701a9046e158828f0ac9034e04982e3233204cc09680d3091e047c08d883f225220ac2e1851f2181047e0968133091e01bc038818b2146333c1a6858108460e343a484308237211c86c40d3812646641718847001a1694667872121b1028604982e32332211c006806f024e04cc096851301a6046c05085a5023e425c691411f8b4a43cc1d084c6823718cc2e5815f1a3a1642069c847001a1c8408f85cb0472046c069411f891e1124415883e823717a4423800d0c66172c06a81cb04ca046c33d923482371df47ff40d59e863dac0ca8fa481a73cdc7c481951ebd0286224848d0a2e0a0a049c23f00de024c3418071024e04cc09682e5066a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2022c0130d0e000c34285a90c42095c4768044818301d467340bb80261a1c31585c50fe21a1203bc09313b5013627281530136157405d8f688007000c09590cb018a1504196924f0632003481b80770182032c0268349025a1d1499880ed0ede1dc425082ff0ec62114837889d093a036431a8291088e33ba026c12b219603149278319206e032c20384e7009a1efa096c46d078e14b2095c3570c9a1c74001802880c3004c34480b5016e101403041238b8e291a07dc63710e5031e88b808980620222054d1c124961a22053c5e704ba03ea050d1ad0d661a22044c037016d006620e8edd04ce3bfa009c443001a028400981450886048c050800d003218e4220842503861c740a984c507aa0222050c123088600342208019084a021c009834f0142480c92783630182335415a809301520f4420a84a1048a1a742038237013648b46a880a70a5e1694390827f258e24cc27c85b7022902a606380a9093a04ac2a940a987aa02a2063c37102560bfa054c1c3011308b404440a1987e1104013844302461504009800d0032109481b80c10142055406380a9080e1a7426a41238032110c0068413002615f417d837f08822b742b340a98df21d8481d8443218a218c865852c8143110c220800d0ace150481b90cb249e13ac24e851510c6009a022c103004d004e1aa8645002601141128941015101162218309227e011432283550142338432280130d010286009864506aa1a04963913d0e21004e32283550886021c00c800d0882168c53892c70e2a1c4428f8517015223cc2d885b3092202840098c4481530d54322844301510286221800d088200642d1864506aa028418480a998a601dc02240a1888246441aa86450e2a145c28f80190886003496380a10e2219f4054822701560b8a054c5fd0042168c322835501520a8462940a9810e073428285ea8033048c00c861b0c22219c651401982462a3c05482a5003102a609181c503fa02a41bb41238886110400c91990006048a035c06b1a5a34f40d68d3082474444554818b031a30cc0028581071a0b8a00cd19908860034091812d015600640498003032a3acc7528de70416051200cc443025a02ac0918019057e0cec0a984e50c3a026c6f1412da332110c09181430882009c0358151019634c40968d2e82ab127417f863b09ce0f541a4855d02aa1dcc39b84212196055c23641518886048c006801d066a44fc0a840eb8aba03ac67990c682a3110c091800d0289050e0918443001a46640a1814584e20cea0a1c443233205140a984e50136000c2a781430a1a037e0ab80f10d7e3da414790bd01bd050e2219199010e048c0a28151066a054c272809b0882158c27c904125ca029c054814303f10546001854f0c3a054c272809b0b920b9467f8ce71aaa381c024924a828b110c8cc800308860afa0a1c1e90092071c45380cf0c2d048e32286948213071444982228207040c2f08505062a396a050c39d22ca4c942674087810e2f3c08440878142021c00181f30e3a14d42868c430a9d042605086fb010e04242e58501024605ea084c1090142021c0e0814306c60cb437b800300fa139429a850d089e0e4c15485c90a9e0d5435083470289050e049810901421bec2e5863302860d3c927844b046e33546a8414380060b92096c2330c3904268cc81088247074c32588528213042404385010196040c2f080a11cb61c740bc41098196021c8cc81090196008c0508087233204b2084c1c10cb5032e8cc80028143021c05080c5801a13c417d864d0052134481b8077249e10cc060823f06310286326802906ae000a043c64d010e432c01440878286042405081f30006150419685630e3a153c0a983470d3605443b787730eea1d8c422878d048e16f467c8169010a031406585fd24c20cec04d808707260cd45378122810f021c0ef86070bfe07640ad821482a349841cb414382121c7429a4109979e028637d810902a2158c93090cb069e18cc2e5919906c647e405082371aa104268658108824708440ff410985ca172437d86330b961bdc2b18109039e1c7427285350a9e0d1c1228e3124c21e547bd81430f56081c10482051c1e3f4c4218f58817b048c05e418f831e086a14ecd651ace099c6b6427785160a241328d311d7a20fc75a42738b4245740bbcedb1dfa099c774414787421604896805b005e45f40bb80731bf613ec08d814684d309a4139900904c6405a139c29504ce3ff2134cff51fba0a047f3411984d20ae408c82891fb909a67f7902304ce40120f1c1e31da9093e1278f7e84bf3e147c882651f4109467c98f8704ca3e8a10dc21b1fcd093e6b4826f1f15092e52b909684930e64006421b9ffa09bc6cc41e39a7209bc77141d7802e07b463641bb837630820eacd35050a3b4a0e8c269150506f625a891e83771c745de418f831e098c1428d82831f3f741568d8e8313388c3398e1c80c31a1c03080f28307076c23c858101fa003c84b4181822a20840a7416782ce2a1c1478d4a82cf06046a5810d02ce3cec1458d4c8303022c3028b1e822f045c7ff8d9b04de3fa20b5d017055a368a0aec295057636620a7c14f02ba0a241468da082bb363c1309004829f368c811828b2011048e0a7852a823f43dc13d86b10bcd046615c8ff4822f045c7ef82851b09045e15682f2820b) (ReplayFast.packedGroup 6 0x11cc032c007000a0f74796404781b6011c056801300ca03142f4803f81a200fc15d82611dad01960708065221a046c0ca80ad008e004c04bc5e905c5019605080650a4e011c05680d905c612cc0c9407b978636dc04540658a5600842fe80d90a5602b40328035186a326c0d58c9680cb14ac1858317028202b40708013012e07ec03d809902d217a40868064813301ec295830b0e12039404c410d9d3e1cca072c3110f3e1c4a04cc0130bd232bc37180130bd2026203dc52b06160c5c0a080e1012e07ec09f870906220d8402385af02da16e403d80e500ca05f40e48099821a343a032c52b008e02b4070806505c501ee0b4888a808f03842019115213a00dc202858301be01ec023810308e614ac185831702f610da023c0e1008e02b404c80ad01c23ca40238d3d1dea0a2c7734047808e44520bdc1fb09c5059e07080ed007104f604d812101da05e2032c065004d041e083813d052a098c806413d9fbe0a047fb413b9efe3e0c1408f7c82730a0c0794127850239e2092cf8b04ce3dfa083d01b024e3ffa06ed001203a099c7f5403f807e0342067c26d021d00fe77a803f1db1026606e8261051a3b92049d10f0e0202d2028c11101d60262023c04d105d00ee0a7863f0cca1954805828b1b4900e60e581150072005401d91a1248e04e40c681072322024a01dc0390396045400a81250026011c0c0814f000e236c01b803b00fe10042d98a61015e04f4856862d0be6433c1728297044a033a023c1cb022a00e400a85fd008e024c09e8051223a09ac1154051822a4274092801305ca432c14c81c102cd011e24382488073072c08a8047007204ec0ed84870b0223441538050808f072c08a804704a6036c0b440478396045484e8125002618bc0a7817b039a0b7c06d81690716436402388da839b03a40e090cb05c905ee00982e10256066c3348d07129205ea083d149020e02ba0e5c0db0131071e128865104bd04663348118838b2ef4077801e8007075c0014185830a000a06ac0d50005070e178800282bf057c00141bf859e000a0b2c1650005010e02180028237046c00141bd9136000a0a4c149000506de387800283370a4c00141958932000a0c9c35d0005063636f800283170784001417da36a000a0bdc6ab000505e60f8800282eb07b40014017802e000a0b8c6f3000500f601e800282df45e400140418082000a0b4cdd30005056e6a3800282ab483c0014153924e000a0a8c45b0005051e48f8002828b12240014143912e000a09cc875000504de8a08002825b4874001412b87a6000a090d105000504761fb80028223157c00141038ad6000a078c4f7000503b627e800281d713ec00140df8a86000a06dc561000503662b98002819715bc00140c58ada000a060c545000502861628002813715dc00140998006480404f80710136028476380991d950286001809b2402027c0508ee5018215c477680c304c63b5a060c003088602ec41f935c8143000c04d92010142110c06080bb1d6e20fc0db8ee68183000c2218277051202ec41f909d03523a6205dc5e902fd028600185710186028477182651da9028613e81cb1da5026e3be80030aee000c888814721b1026614482651d8a20dc76640938272027c09b408d84ce1192043c5d9053a0a3415d8f7c80ff4d8400a874680fb17c403f4077829a0bac0f34075837a000a036c121000501361f88002808b3bf46dd83eb1db100ce73b8e7b04ce39fa014c5cd003b425c02d8802801b0d542a44003811a00cc0228645001a013400e80030256004c0368029089e18ec8cc82c702fa01dc250822d191d00a603680450c8a000c8ef8033009a004c014807506c601de03b82e88053193400180290d3a04ac02286450006466430e8153001a013400e84e501360b9403691df0026021c15e875b0a1a3d64703856308920284347804903d21c4c054830502220802036c033008a1914006804d003a193400180290256153c2aa85530d3a466429e841502de070c304822d043100ce0228645001a013400e800300da1554019841508de321a036c04d008a191400191df006601b403ac00d003a0b94060406d809a00cc0228645001a007431a864d000600a4009832d00da0d8c04980b7010a16f43b0876520761e2c3cc817109ce05d43c3406d800630fa026cbcf008a191409580030a9e13940a9804d09b2167c009800d00ea03ac472806c80eb04ac026806709b10136026812b07260114322833b0386021c32680030052150403e850d0ac613e4224819300ea18740cd81bf0dca3d3203ec12b09ca0114322833b02a6026c00180df0a9d013602286410c7a1914043800302560cd48cc84e50a9e0cec0a9809b009a067412686a725f208ec35d850d01e23da43b887a500fa036c13c82b5079d01f6272833b02a6026c7b487710f4a03c42cf83ce809b4664022864502560034537808500d9011600986850d0e16a42fe812b0176011447c88ed0676095c307839304aa1312022c12b0176143400180450a9e139403e804d004647fc22780990eb50136286804d067501f606280130d0a1a1c2d4804501760034318807d04ba15ea03ec087000604ac0cd807c818b04ac05d80130d0a17f412b860f0726131418182550675011602280bb02561364009868700061a142d4800d020623e4476860f023a)) (q (ReplayFast.packedGroup 6 0x341d190cf05f2087c14d86b51d99008e00680a1009500260508047015e00a40048023022900a600c804701c2007440583ff0b1622f40724023801200fc00c40098052003400485ad0b66002a004c029001a0384009838d000e002493385e90017013c011803c8013011c070838d000a002c00481db0032004c072882f007217a4070810f0032059c080403981be040c7204029808e02bc07080130bd21d4406880130052025a00cc0a1001a00e402280190052013e03280231f4d0066022803901c200641c4800d009e019402c86691b463fd4137900880cb008c32e902e80b3013c070801907120114006866904e5013e01c8ebc808b00640248879001900e607080190712003400980450bfa01fc01c804981c2004c8ab8015224d01160068045009209cc014866f010d0126330800c808b0034011800d007b19bc32b8fae807716d42d881430af218ba01cc66f0cae3ebc2008f870576099c6b783a11f25008e32886690cc23ea200cc5830b02004c06d802300061c5418280190e76039a00cc04701b6008c38a830501c2003400980030bd20c3c48c862f007600e442e811d0b060bf4032838b0c9e038400680130c5e1a8c00680e1047a00640e8403b8b02038413f83a1049500e601c8119038d00e685888830076085a011c023018a00a401c4023802631b401180a301c2003c85a800300220d5406d8585008e00f401c80af1a160c4c1848317017a12bc22a403da222459411183170979008e009915b004617a417180130bd2456c01c8023001a00f40998041809605dc10f935b0b6a3a6201ec0ab002617a4636915b0072066c00180c5008e002c011835501b6160c00680e10a061e2486584af0a5639ac1ee808104461fcc8aa808300961d0466d81768073013c011c01318da036c02380e1071605c40038005216a002c8ad80390a56066c0628022807303841c5800902e2161400984550336008c25780028047038444182532162100400680130132085c0a7823d0cca06e41588ef4801b00e4070803d002600c41c685b70046011c84e8059001900f602380af007a1d44050803901c2034201cc0130bd200f40118013008e038400f800d0052025c1398039008a02340244039807a004c02380e1003e008c01c8029012e09cc09980450092099c75a81a11d4e1fcc0d68e908073013c014803c804700f4070801300fe448c1aa8175004644ec3178a610e76117c184803902fe45dc9a04039802600f4070807f22460d54011862f045e022c0ba873b08be0c24530913b001a17b406a806d059a0b8c04180ab22aa088a011c0e1002600f403f912302ea0d540068047002a0774011824322ae022c2d9803902fe035403682cd01060b8c8aa80ab05f100e68888108801b0384009801f02562ed41ea8a310aba00f431a8425007200a40068bc302ae107c3f287e720de01ac02080ed00da079412c829115ca1aec0ba4041803e2ef40e28537088a33c43d8400d807a00a401c80130176003400980e1025600e401e8029008207145de80eb00da44c486b400d802603840958039007a00a402081c5022201ac06280eb00da00342c187892196087407f8e54801b004c075806d025600f4070801f176a0f5431a84251462432c006821d04b22b92035c013007200f405d8029808e00a2020c14501e20104009815320c205fa020c5810b5600740bf403981c2010401c804d0e5900e6070803d008200e4394806d213a06140354039808e03ac0e580af22ee1ca401c404181c24274009812b176a2f0c0ab804710163adc74981ad0bd23b9a01ec12b01c2004c050803d003a010484e807d176a02740268bc302ae3adc77381ad1d250276020812b00fa011c070909d04a6100468d80f681330384009825311061004074814e80fb01f4009804101c2011c04c80df01b6036204cd09d04d6026203ec0130082038484e8047114201f402680998802016203ec047008203844508103018a004c050803d003a00e484e850308e601642fe88c1004201f4295405983fa346c124871d15790106050803d003a0b8c05580410406013c081820d00b221748424041808200f400e804f0206028409580e10026007c57d8ae505c602ac04c80ef160203b4026806d160e055c00b885d05b21c74763909b05ce08d458740999dba3b4c20e8de88073011c070803902ce03ac1c4838b0b0a160c004845500c9013e050817e803b011c00e403d8026038403f803d018a007c0508047020602640ca8019808e011417181770156012413380191bd23ad46d98edd041e013c04e85be809336d41f58ed28033099c00c8de8807f011c078880b05c500f601e85d3222203842c080a1007205fc1c481db071a054c01880ce807b028401e8203009201b401f80ab015900fe050803d040603842c08047007d039608880df214101260708581008e072c01fc0af00920e3401f403d814200f40e58130807b0384050803d015600fc068d09d1af100f6036804701a2019c072880b01be17442c5804701c204441cd800b089200f429583dd000e057c2c58581092e420a072c227002603842c080a1003e0e2458080ef1fda3d6c0d08f8080cf019c03640d180ce02842eb8013044e2bec0688b0702ae400c7b081a11f1903462c5858108c102b6033821280cb040c06280648133162c2c08389071a) (ReplayFast.packedGroup 6 0xd0416c81ef1812037c0aa402583fa05640184021825a009a00dc2d9059229e2002c003000a026a006c03503c5001600181f5009603ac010801b01da000c09680c300e201bc09781290266000409b85190a3a4ba402680050c3e013c006400581b60f8c0128005060e0c3406940258d121a1c0128047099616d4320819d01ba1a4c13c404f8c3e16e43cf86db01b90136001827b023e1a2486d82210aea09d2025c0ed00060084099836300e20004075863301523a540e48f9d03523f12023c00d0daa041a010c12d000603b407580c300c2024c0108117008e008e00181f4804303b400180c301d60184049802300021b3c01092e71d2a06ac69c404781da187a020c6fd019100fe3b68d6903663e5a016c02d007d00ce0198047008239d2024ce3f1c76098c71e403f807e349a016c02d1cfa096c73d4047852a098c73e4041824e00ca01fcd2b050234a201ec0290a0500de01e9153005202dc01b838f0b0a02fc88a80b500ba10dc06d83fc807b00f409480570972024201ec39f01e500b6142828d1cfd0036006831a8047000c016824e801f000c011800e8077000c05a80b300b6228a01ac03d03a900c608281d0804704ec13182951f1d007600180fa8037016c01f400d8082098c14a8fbc800b09e413d833522fd000600180eb01da00ec0238005001a031c1b1801d025e1cf400084650036170c024401b8bce442c2d7801b21ee00d200ec047000603ac006809301da031c00280310db61cf400e400d800a011c076800d00de008c83d90dd0b0206440cb402381d6000c0118090801b000c075813901da011c0028003016a012c2c08c4d19fd0016002800d009a145c0e1404d800604da025c00301120e3a006c00d000a03ac0308581001a0014023803b000603b407581af009604b4061404b800604ec02086f100064d340d48f3280833ed41408fb0801b011c1b1803b01da000c063800d025e04a405385ab21ee16bc00d80d5006b22dc79b8fb903523e2200dc73b1c91003600180eb012603b40638047007600b4018801b014e0034020401b800603b4063803b01d6024c0168047006202dc05a807901f203d400d8035008306d40d48d48800b17a40238363008e03b4001804b20f6030c044881f23ee002c05b80b5000a0214047850b008204d498c8cf501ad002e0768003011247dc40f907b01d604bc264827b0382002c0458bb500a62f0c06681570dd5012e023803b01d6000c0258129055e0242025c0eb000603cc24281a2808f03b400181bd018604cc0758139008e17a2024c6bb002d011e09980ed000606f406180eb00c2024c01d81d4808b03b400180c3016a17a407991770239010607581c101da01ec029403b80060de401d8075008203ac01d8023052a098c1bc8003008a09a47c7866b0d12007a022c263007603ac0118045055a34da022c133025e01142d590f70b5e04cc1b180ed01d6000c0fa81c91f7e3cf40d48f94808b17a40018b170bcd0106075803b0046098c1f28ee8807f000c88788510d0d00f615682631a6d00ee075800300760a0c14a8094807716a42ce803984ba005a018c03104c60ab46ba40319ae60a147d8402d805a098c1568d66805b35941428f7c800b199c002400b8072000c018802d016a45dc0798003007202dc0058136807300ec01c8003006209a48ae802c807700e411c803b0ce6018a01dc0031f3219bc80b40398cc2199c0018039047219a47cb4039800600c401680390cd6198c7c1826322ba3e3a01cc0310cd2000c016915d001d00c632685e88053000c09e400580520014001818f027a031a014c003000a00a46c78d990502368a014c02904b60a148044029a02e0a347fe40118602215a002c003002200140ae816a8023000c88885c7000a00441568f630332179c2d78e94802306c468f91770d0a17a2002c011006244440028f6d033e3e9a002c0390052001201cd111002200c47fa8f5d1cce16bc0cc8f34800b32c476d882f022200f40a48007000a425c4488581071211dc0db40318022360c6d185ad0b8e00a4143838c805303042d68cb1264a1dec0888005071e03c40df83f9019500460088d83001200a4078907b0bb2444402f4029807211f401d8da68023096c0148031001200fc4178cb1002200e423f8e4702160e7c740403f8062096c65884b9007e0044778403f9e560f9a01ec1830e5900c613085d9006200f424281a6807b098412d8031202632c408881a503663d02018c25b196200c4008803d01e241ec0d98e94807b32c40188011007211f4810803b8bda4d3a01cd099073a16041604031804e03b407588b88023031408183f9007214ac2569099073a0044975402984b6000c7f3402380060a0a010c2dd003b0bbc15682851fc10066001813d037a030a009c0031daa3ae476483590389003e00181251f2d003683d85af01e5002e06f80c12229002604d80038032003402380e100260024001877d003a202c8ae805100fe03c4033863e8007002400c80df001a03840098021107e00c41208167071a002c63680db00061c3406c800f00720c5c168400f81c200c41c6801901fa003c0394021802617a400688790046008400c804d0012003402380e1002609cc03f80490bde448c2c285a90b6a00ec001835502ce1b34014862f0aea124c1768040805300640b380090156))) (q (q (ReplayFast.packedGroup 4 0x4c0178353045e0b6c008403d805e004416c82d509a61c64595401f805e00d4180921705aa40dc04587190006007a019c0b90f9500be0028032805b0cb45e5402780b600bc0124001800200f2012c01300e5007e09e808b000600d44d780e30192062200bc017000600d40048363027a262c28140178006004c00f802d001200dc01381211376432c175814d0296171c25b85e7002e05bc2d485af22b61d2c2718024804f007c0018037024226ec8658013004e00b401f86850c821df4175814d0452179c73590f70ebe012201fc2430b5231f42f34037802600ca016c013005a00ce0018178805b007c0048003002600b40b785ed024226ec048402d804e00dc34486870c8200241a9802d024226ec5238090805b064c0898033118200b201bc0370011007e00f872302c5004e000800880170c1c18681508003000400285e88003000c00080eb050603b400580f320f600fc74a400b806a00140e58001026617a40058013000a00d40e58133000617a4005818b00020304205840903ee02c2009c0050bd2000c09e8035000a3ae4777866f002500d6004800506c6027c0de8044806300a40188009000a0d3c28190cb187900c6096802300620024002802702e60cb401e80030242432c5d78b6305ee28a2018c005004e1c740b2823302ca) (ReplayFast.packedGroup 3 0x51c4418091004e182c86c400b802600dc00485e9005201b400280690006008c00590cb00ed002e26681bb0a660c840164005856a1bc436d801121960014001801306c601b4090874105b20b245b5871902e6002c0f5822f002a0cdc1aa801b0bd205845658231001e12dc7d640058022432c00280030242487c3a0842b003e0b641648b6d16ca056c5658a190f9a1d8481d90c50061007e00280208023004401a82db0601004600f802f0026004416182d90e4626d2008c01f00261d0400890cf0dce1b6c03682c916ce28645b2833d0ab600ca008c02f00220b641648b6d0e322daa00fc013007e007c011803c807f)) (q (ReplayFast.packedGroup 2 0x5c01782b70242432c11482eb2216179c7358fc500923f0c87b8040802b004c0364011825a002a007c00b00061a2401481870122004c0058003001e1a1a003c0030012004c09e85030016010c00380b3005646642718024800f0154012800703360292007d1770075002e0018037005217a4088800b0336) (q (ReplayFast.packedGroup 1 0x48c00480010032000c00780b501e645dc15540058046003c00285a9001619dc01c40058006004c0058015001e001c00286850b861df40188011003a) (ReplayFast.packedGroup 0 0x280010032000c00640018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29263 : (runProg 6 (evenMask 217) (s29263,get4 s29263 0) p29263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h60 h64 h72 h78 h79 h80 h88 h100 h103 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29263 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,Z7774,(R u1 Z8 1)⟩,⟨(R Z1147 u88 88),(R Z5220 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,Z5809,Z1962,Z1962⟩,⟨Z2748,Z7092,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4223 u79 79) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R Z5454 u100 100),Z1360,Z1360⟩,⟨Z2178,Z6202,Z2178,Z2178⟩,⟨(R (R Z2888 u88 88) u128 128),Z7372,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z560 u79 79),Z4531,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1481 29),Z5568,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2291 u124 124),Z6578,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3202,(R (R Z7476 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z954,(R (R Z4927 u79 79) u100 100),Z954,Z954⟩,⟨Z1736,(R Z5682 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z6842,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3527,(R Z7645 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7809,(R u1 Z37 1)⟩,⟨Z1193,(R Z5254 u79 79),Z1193,Z1193⟩,⟨Z1999,Z5848,Z1999,Z1999⟩,⟨Z2776,(R (R Z7192 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z329 72),Z4333,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1401,Z5476,Z1401,Z1401⟩,⟨Z2210,(R (R Z6307 u16 16) u80 80),Z2210,Z2210⟩,⟨Z2965,(R (R Z7409 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z590 u16 16),(R Z4571 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5600 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2319 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7505 u88 88),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R u20 Z996 20),Z4975,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5715 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2529 49),Z6864,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,(R Z7668 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R Z1225 u8 8),(R Z5279 u79 79),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u72 Z2072 72),Z5994,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u127 Z2818 127),Z7243,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z455,Z4388,Z455,Z455⟩,⟨Z1419,(R Z5511 u100 100),Z1419,Z1419⟩,⟨Z2236,Z6366,Z2236,Z2236⟩,⟨(R u127 Z3037 127),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4616,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z5621,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6791 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3359,Z7547,Z3359,Z3359⟩⟩,⟨⟨Z1042,Z5006,Z1042,Z1042⟩,⟨Z1832,Z5738,Z1832,Z1832⟩,⟨(R u49 Z2591 49),Z6948,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3633,Z7706,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1328,Z5422,Z1328,Z1328⟩,⟨Z2151,Z6086,Z2151,Z2151⟩,⟨(R u64 Z2851 64),(R (R Z7305 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4472,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1445,Z5536,Z1445,Z1445⟩,⟨(R u60 Z2252 60),(R Z6462 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3062 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4668,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5654,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6815,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3451,Z7598,Z3451,Z3451⟩⟩,⟨⟨Z1114,(R Z5031 u103 103),Z1114,Z1114⟩,⟨Z1925,(R Z5772 u100 100),Z1925,Z1925⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z7068 u16 16) u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3679,Z7739,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,Z7782,(R u65 Z21 65)⟩,⟨Z1152,(R Z5231 u79 79),Z1152,Z1152⟩,⟨Z1971,(R Z5821 u103 103),Z1971,Z1971⟩,⟨Z2754,Z7100,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z267 14),(R Z4235 u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1381,Z5459,Z1381,Z1381⟩,⟨Z2183,Z6242,Z2183,Z2183⟩,⟨(R (R Z2892 u88 88) u128 128),Z7392,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z565,Z4539,Z565,Z565⟩,⟨(R u93 Z1486 93),Z5575,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z6630,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7484 u16 16) u80 80),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z982,(R Z4933 u79 79),Z982,Z982⟩,⟨(R Z1759 u100 100),Z5689,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2510 113),Z6848,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3533,(R Z7649 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,Z7821,(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),(R (R Z5260 u79 79) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2032,Z5864,Z2032,Z2032⟩,⟨Z2781,(R (R Z7197 u16 16) u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z383 72),(R Z4339 u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1407,(R Z5484 u103 103),Z1407,Z1407⟩,⟨Z2214,(R (R Z6318 u16 16) u80 80),Z2214,Z2214⟩,⟨Z2989,(R (R Z7415 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z600,(R Z4583 u100 100),Z600,Z600⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5604,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2326 109),Z6771,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,Z7513,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4981 u100 100),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1820,Z5720,Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3578,(R Z7674 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R (R Z5286 u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6030,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z2831 127),Z7272,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u14 Z472 14),Z4403,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 Z1423 60),Z5519,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2240,Z6394,Z2240,Z2240⟩,⟨(R u127 Z3044 127),(R (R Z7436 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4631 u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),(R Z5628 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),Z6796,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3378,(R Z7567 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5013 u100 100) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,Z5745,Z1836,Z1836⟩,⟨(R u113 Z2605 113),(R Z6975 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3642,Z7715,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,⟨Z1335,Z5431,Z1335,Z1335⟩,⟨Z2158,Z6118,Z2158,Z2158⟩,⟨(R u64 Z2855 64),Z7311,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z512,Z4495,Z512,Z512⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5545 u100 100),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2256 60),Z6494,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3066 60),(R (R Z7456 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z908,Z4687,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5658,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),(R Z6821 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3456,Z7614,Z3456,Z3456⟩⟩,⟨⟨Z1119,Z5037,Z1119,Z1119⟩,⟨Z1940,(R Z5781 u100 100),Z1940,Z1940⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z7072 u16 16) u80 80),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,⟨Z3684,Z7745,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,Z7797,(R u65 Z25 65)⟩,⟨Z1160,(R (R Z5239 u79 79) u103 103),Z1160,Z1160⟩,⟨Z1975,(R Z5828 u103 103),Z1975,Z1975⟩,⟨Z2764,Z7152,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z285 72),(R Z4248 u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1385,(R Z5466 u100 100),Z1385,Z1385⟩,⟨Z2187,Z6270,Z2187,Z2187⟩,⟨(R u113 Z2927 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z573,(R Z4555 u100 100),Z573,Z573⟩,⟨(R u93 Z1491 93),Z5587,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z6666,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7491,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z986 u84 84),Z4960,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1763,Z5700,Z1763,Z1763⟩,⟨(R u113 Z2514 113),Z6853,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3543,(R Z7655 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,Z7834,(R u65 Z65 65)⟩,⟨Z1205,(R Z5264 u79 79),Z1205,Z1205⟩,⟨Z2038,Z5958,Z2038,Z2038⟩,⟨Z2785,Z7212,Z2785,Z2785⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4352,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1411,Z5492,Z1411,Z1411⟩,⟨Z2219,(R (R Z6330 u16 16) u80 80),Z2219,Z2219⟩,⟨(R Z2993 u124 124),(R (R Z7421 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z607,Z4595,Z607,Z607⟩,⟨(R u93 Z1528 93),(R Z5610 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,Z7524,Z3325,Z3325⟩⟩,⟨⟨(R u20 Z1004 20),Z4991,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1824,(R Z5726 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2553 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3594,Z7688,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),(R Z5293 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6050,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2842 64),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z488,Z4428,Z488,Z488⟩,⟨(R u20 Z1427 20),Z5526,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2244,Z6414,Z2244,Z2244⟩,⟨(R u60 Z3054 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4643 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z5636,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z6803,Z2382,Z2382⟩,⟨Z3417,(R Z7575 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z1095,(R Z5019 u100 100),Z1095,Z1095⟩,⟨Z1843,(R Z5759 u100 100),Z1843,Z1843⟩,⟨(R u113 Z2615 113),Z6987,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3651,Z7721,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4115,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1351,Z5436,Z1351,Z1351⟩,⟨Z2162,Z6154,Z2162,Z2162⟩,⟨Z2859,(R Z7339 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z531,(R Z4515 u100 100),Z531,Z531⟩,⟨(R u29 Z1469 29),Z5554,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2260,Z6535,Z2260,Z2260⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z7463 u16 16) u80 80),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4696,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5664 u100 100) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2483 u80 80),(R Z6826 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3463,(R Z7633 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z1128,Z5047,Z1128,Z1128⟩,⟨Z1947,(R Z5794 u103 103),Z1947,Z1947⟩,⟨(R u113 Z2713 113),Z7082,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3690,Z7750,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,Z7804,(R u65 Z32 65)⟩,⟨Z1171,(R Z5247 u79 79),Z1171,Z1171⟩,⟨Z1987,Z5839,Z1987,Z1987⟩,⟨Z2772,Z7181,Z2772,Z2772⟩⟩,⟨⟨Z300,Z4327,Z300,Z300⟩,⟨Z1394,(R Z5471 u100 100),Z1394,Z1394⟩,⟨Z2198,(R (R Z6298 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u60 Z2949 60),(R (R Z7405 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z581,(R Z4563 u100 100),Z581,Z581⟩,⟨(R (R u93 Z1499 93) u125 125),Z5593,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2314 109),Z6734,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7496,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R u20 Z992 20),Z4966,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1791,(R Z5710 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2518 113),Z6858,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,(R Z7662 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1212 20),(R (R Z5272 u79 79) u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2054 u8 8),Z5978,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2810,(R Z7235 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u1 Z408 1),Z4364,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1415 20),Z5499,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2224,(R Z6354 u88 88),Z2224,Z2224⟩,⟨(R Z2998 u124 124),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4604,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5615 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3337,Z7532,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z1008 20),(R Z5002 u100 100),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1828,Z5732,Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,Z7694,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4079,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,(R Z5301 u79 79),Z1316,Z1316⟩,⟨Z2140,Z6066,Z2140,Z2140⟩,⟨Z2846,(R (R Z7299 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z500,Z4452,Z500,Z500⟩,⟨(R u60 Z1432 60),(R Z5532 u100 100),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2248 60),Z6438,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z7447 u16 16) u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4655,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),Z5643,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2393 45),Z6809,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3434,Z7585,Z3434,Z3434⟩⟩,⟨⟨Z1105,Z5025,Z1105,Z1105⟩,⟨(R u109 Z1906 109),(R (R Z5766 u100 100) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z7017,Z2628,Z2628⟩,⟨Z3672,Z7734,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4212 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,Z5443,Z1356,Z1356⟩,⟨Z2171,Z6182,Z2171,Z2171⟩,⟨Z2869,Z7356,Z2869,Z2869⟩⟩,⟨⟨Z546,(R Z4523 u103 103),Z546,Z546⟩,⟨(R u29 Z1474 29),(R Z5561 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2272,Z6550,Z2272,Z2272⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7471 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z934,Z4716,Z934,Z934⟩,⟨Z1712,Z5674,Z1712,Z1712⟩,⟨(R (R Z2487 u80 80) u128 128),Z6833,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3495,(R Z7638 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5211 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1951,Z5802,Z1951,Z1951⟩,⟨(R u113 Z2726 113),Z7086,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3710,Z7769,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7776,(R u1 Z18 1)⟩,⟨Z1148,(R Z5224 u79 79),Z1148,Z1148⟩,⟨Z1963,Z5812,Z1963,Z1963⟩,⟨Z2749,Z7093,Z2749,Z2749⟩⟩,⟨⟨Z244,(R (R Z4224 u79 79) u103 103),Z244,Z244⟩,⟨Z1368,Z5455,Z1368,Z1368⟩,⟨Z2179,Z6210,Z2179,Z2179⟩,⟨(R Z2889 u88 88),Z7374,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z561 u79 79),Z4532,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5570,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6582,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7477 u16 16) u80 80),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z962,(R Z4928 u79 79),Z962,Z962⟩,⟨Z1737,(R Z5683 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2507 113),Z6843,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,(R Z7646 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,Z7818,(R u1 Z40 1)⟩,⟨(R Z1195 u88 88),(R Z5256 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2001,Z5853,Z2001,Z2001⟩,⟨Z2777,(R (R Z7194 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z332 72),Z4334,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1403,Z5477,Z1403,Z1403⟩,⟨Z2211,(R (R Z6310 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2978,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z591 u16 16),(R Z4572 u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),Z5601,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z6758,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7506 u88 88),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R u20 Z997 20),Z4977,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1815 u100 100),(R Z5717 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2530 49),Z6869,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3574,(R Z7669 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R Z5280 u79 79),Z1254,Z1254⟩,⟨(R u72 Z2076 72),Z6006,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2820,Z7259,Z2820,Z2820⟩⟩,⟨⟨Z459,(R Z4390 u103 103),Z459,Z459⟩,⟨(R u60 Z1420 60),(R Z5513 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2237,Z6378,Z2237,Z2237⟩,⟨(R u127 Z3038 127),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4623 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),Z5623,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z6793,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3372,Z7549,Z3372,Z3372⟩⟩,⟨⟨(R u29 Z1044 29),Z5007,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z5739,Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z6952,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,Z7707,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4092 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1329,(R Z5423 u103 103),Z1329,Z1329⟩,⟨Z2152,Z6090,Z2152,Z2152⟩,⟨Z2852,Z7307,Z2852,Z2852⟩⟩,⟨⟨(R Z508 u78 78),(R Z4476 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1451,Z5537,Z1451,Z1451⟩,⟨Z2253,(R Z6470 u88 88),Z2253,Z2253⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7453 u16 16) u80 80),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4675,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5655 u103 103),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6818 u88 88),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3452,Z7607,Z3452,Z3452⟩⟩,⟨⟨Z1116,(R Z5032 u103 103),Z1116,Z1116⟩,⟨Z1931,(R Z5774 u100 100),Z1931,Z1931⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7069 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3680,Z7741,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7783,(R u65 Z22 65)⟩,⟨Z1154,(R Z5233 u79 79),Z1154,Z1154⟩,⟨Z1972,(R Z5823 u103 103),Z1972,Z1972⟩,⟨Z2757,(R Z7107 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z270 u8 8),(R Z4236 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1382,Z5460,Z1382,Z1382⟩,⟨Z2184,(R Z6246 u88 88),Z2184,Z2184⟩,⟨Z2893,(R (R Z7398 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z567,Z4540,Z567,Z567⟩,⟨(R u93 Z1487 93),Z5577,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z6654,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3209 u125 125),(R (R Z7486 u16 16) u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4935 u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1760 u100 100),Z5693,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2511 113),Z6849,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3536,(R Z7652 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,Z7823,(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),(R Z5261 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2033,Z5875,Z2033,Z2033⟩,⟨Z2782,(R (R Z7199 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z386 72),(R Z4340 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1408,(R Z5486 u103 103),Z1408,Z1408⟩,⟨Z2215,(R (R Z6322 u16 16) u80 80),Z2215,Z2215⟩,⟨Z2990,(R (R Z7416 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z601,(R Z4584 u100 100),Z601,Z601⟩,⟨(R u29 Z1509 29),Z5606,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6773,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3319,Z7515,Z3319,Z3319⟩⟩,⟨⟨(R u20 Z1001 20),Z4986,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1821,Z5721,Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z6906,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,(R Z7675 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R (R Z5287 u79 79) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6034,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2836 u103 103),Z7275,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 Z477 14),Z4404,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u20 Z1424 20),Z5521,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2241,(R Z6402 u88 88),Z2241,Z2241⟩,⟨Z3045,(R (R Z7437 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4632 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1580 93),(R Z5630 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2361 109),Z6799,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3384,(R Z7568 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5014 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5748,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6982,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3644,Z7716,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4103,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1342,Z5432,Z1342,Z1342⟩,⟨Z2159,(R Z6122 u88 88),Z2159,Z2159⟩,⟨Z2856,Z7316,Z2856,Z2856⟩⟩,⟨⟨Z518,Z4496,Z518,Z518⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5546 u100 100),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2257,Z6510,Z2257,Z2257⟩,⟨(R u60 Z3067 60),(R (R Z7459 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z926,Z4688,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5659,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2466,(R Z6822 u88 88),Z2466,Z2466⟩,⟨Z3458,Z7615,Z3458,Z3458⟩⟩,⟨⟨Z1120,Z5038,Z1120,Z1120⟩,⟨Z1943,(R Z5784 u100 100),Z1943,Z1943⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z7076 u16 16) u80 80),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,⟨Z3686,Z7746,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,Z7798,(R u65 Z27 65)⟩,⟨Z1167,(R Z5242 u79 79),Z1167,Z1167⟩,⟨Z1976,(R Z5830 u103 103),Z1976,Z1976⟩,⟨Z2768,Z7153,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z286 72),Z4314,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1388,(R Z5467 u100 100),Z1388,Z1388⟩,⟨Z2188,Z6278,Z2188,Z2188⟩,⟨(R u113 Z2934 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z574,(R Z4556 u100 100),Z574,Z574⟩,⟨(R u93 Z1493 93),(R Z5588 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2307 45),Z6678,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7492,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z988,Z4961,Z988,Z988⟩,⟨Z1765,Z5703,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6854,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3551,(R Z7656 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,Z7840,(R u65 Z66 65)⟩,⟨(R u20 Z1206 20),(R Z5266 u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2041,Z5966,Z2041,Z2041⟩,⟨Z2786,Z7216,Z2786,Z2786⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4355,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1412,Z5494,Z1412,Z1412⟩,⟨Z2220,(R (R Z6334 u16 16) u80 80),Z2220,Z2220⟩,⟨(R Z2994 u124 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z611,Z4599,Z611,Z611⟩,⟨(R u93 Z1530 93),(R Z5611 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3328,Z7525,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z1005 20),Z4997,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1825,(R Z5727 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2554 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3595,Z7689,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4063,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R Z5294 u79 79),Z1307,Z1307⟩,⟨(R u109 Z2128 109),(R Z6054 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,(R (R Z7296 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z489,(R Z4432 u100 100),Z489,Z489⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5527,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 Z2245 60),Z6426,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3055 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4644 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5638,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2383 45),(R Z6806 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3422,Z7578,Z3422,Z3422⟩⟩,⟨⟨Z1096,(R Z5021 u103 103),Z1096,Z1096⟩,⟨Z1871,(R (R Z5762 u100 100) u103 103),Z1871,Z1871⟩,⟨(R u113 Z2616 113),Z6995,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3652,Z7727,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4194 u79 79),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1353,Z5438,Z1353,Z1353⟩,⟨Z2164,Z6170,Z2164,Z2164⟩,⟨(R u64 Z2860 64),Z7346,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z536,(R Z4516 u100 100),Z536,Z536⟩,⟨(R u29 Z1470 29),Z5557,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2261 60),Z6538,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3072 60),(R (R Z7466 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z931 u84 84),Z4703,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5667 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6829,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3464,(R Z7635 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z1138,Z5049,Z1138,Z1138⟩,⟨Z1948,Z5797,Z1948,Z1948⟩,⟨(R u113 Z2714 113),(R Z7083 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3691,Z7751,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3761,Z7805,(R u65 Z34 65)⟩,⟨Z1172,(R (R Z5248 u79 79) u100 100),Z1172,Z1172⟩,⟨Z1990,Z5841,Z1990,Z1990⟩,⟨Z2773,(R (R Z7188 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z320,Z4328,Z320,Z320⟩,⟨Z1395,(R Z5473 u103 103),Z1395,Z1395⟩,⟨Z2199,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2199,Z2199⟩,⟨(R u60 Z2958 60),(R (R Z7406 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z585,(R Z4564 u100 100),Z585,Z585⟩,⟨Z1500,Z5594,Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6735,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7498,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u20 Z993 20),Z4968,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1811,(R Z5711 u100 100),Z1811,Z1811⟩,⟨(R u113 Z2521 113),Z6860,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3568,(R Z7663 u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1214 20),(R (R Z5273 u79 79) u100 100),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2055 u8 8),(R Z5982 u88 88),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2812 u63 63),Z7238,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4372,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,Z5501,Z1416,Z1416⟩,⟨Z2225,Z6358,Z2225,Z2225⟩,⟨Z2999,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z616 u80 80),Z4607,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1552 u78 78),Z5618,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6786 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3339,Z7533,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z1009 20),Z5003,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1829,Z5733,Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3616,Z7697,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1321,(R Z5303 u79 79),Z1321,Z1321⟩,⟨Z2145,Z6070,Z2145,Z2145⟩,⟨Z2847,(R (R Z7300 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z501,Z4455,Z501,Z501⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5533,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2249,(R Z6450 u88 88),Z2249,Z2249⟩,⟨(R u64 (R u60 Z3059 60) 64),(R (R Z7448 u16 16) u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4656,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),Z5645,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2395 45),Z6811,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3436,Z7590,Z3436,Z3436⟩⟩,⟨⟨Z1107,Z5027,Z1107,Z1107⟩,⟨(R u109 Z1917 109),(R Z5768 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2645 60),Z7022,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3674,Z7735,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4215 u79 79) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,(R Z5444 u100 100),Z1357,Z1357⟩,⟨Z2174,(R Z6186 u88 88),Z2174,Z2174⟩,⟨Z2872,Z7362,Z2872,Z2872⟩⟩,⟨⟨Z547,(R Z4524 u103 103),Z547,Z547⟩,⟨(R u29 Z1476 29),(R Z5562 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2275,Z6554,Z2275,Z2275⟩,⟨Z3158,(R (R Z7472 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z936,(R Z4922 u79 79),Z936,Z936⟩,⟨Z1723,Z5675,Z1723,Z1723⟩,⟨(R u49 Z2490 49),Z6839,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3496,(R Z7640 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z1143 u88 88),(R Z5213 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1954,Z5803,Z1954,Z1954⟩,⟨(R Z2731 u125 125),Z7088,(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3713,Z7770,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3721,Z7777,(R u65 Z19 65)⟩,⟨Z1149,(R (R Z5225 u79 79) u100 100),Z1149,Z1149⟩,⟨Z1968,(R Z5818 u103 103),Z1968,Z1968⟩,⟨Z2750,(R Z7095 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z247,(R Z4227 u79 79),Z247,Z247⟩,⟨Z1370,Z5457,Z1370,Z1370⟩,⟨Z2180,(R (R Z6234 u16 16) u80 80),Z2180,Z2180⟩,⟨(R (R Z2890 u88 88) u128 128),Z7377,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z563 u79 79),Z4535,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1484 93),Z5572,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6606,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7480 u16 16) u80 80),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z979,(R (R Z4929 u79 79) u103 103),Z979,Z979⟩,⟨Z1755,(R Z5685 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6845,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3530,(R Z7647 u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,Z7819,(R u1 Z42 1)⟩,⟨(R Z1196 u88 88),(R (R Z5258 u79 79) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨Z2778,(R (R Z7195 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4336,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1404,Z5479,Z1404,Z1404⟩,⟨Z2212,(R (R Z6311 u16 16) u80 80),Z2212,Z2212⟩,⟨Z2979,(R (R Z7412 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z593,(R Z4575 u100 100),Z593,Z593⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5602,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2322 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7508 u88 88),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u20 Z998 20),Z4979,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1817 u103 103),Z5718,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),Z6870,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3575,(R Z7670 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R Z5281 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6014,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2822 127),Z7262,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4392 u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u20 Z1421 20),Z5516,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2238,Z6382,Z2238,Z2238⟩,⟨(R u127 Z3042 127),(R (R Z7434 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4627 u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),(R Z5626 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),(R Z6794 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,Z7552,Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1070 93),Z5008,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6953,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,Z7709,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1330,Z5426,Z1330,Z1330⟩,⟨Z2156,Z6106,Z2156,Z2156⟩,⟨Z2853,Z7309,Z2853,Z2853⟩⟩,⟨⟨(R Z510 u78 78),(R Z4484 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5538,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2254 60),(R Z6474 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R (R Z7454 u16 16) u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z883,Z4676,Z883,Z883⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5656,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2435,(R Z6819 u88 88),Z2435,Z2435⟩,⟨Z3454,Z7612,Z3454,Z3454⟩⟩,⟨⟨Z1117,(R Z5034 u103 103),Z1117,Z1117⟩,⟨Z1936,(R Z5775 u100 100),Z1936,Z1936⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3682,Z7742,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7784,(R u65 Z23 65)⟩,⟨Z1155,(R Z5236 u79 79),Z1155,Z1155⟩,⟨Z1973,(R Z5824 u103 103),Z1973,Z1973⟩,⟨Z2762,(R Z7111 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z276 72),(R Z4239 u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1383,Z5462,Z1383,Z1383⟩,⟨Z2185,Z6254,Z2185,Z2185⟩,⟨Z2916,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2916,Z2916⟩⟩,⟨⟨Z568,Z4547,Z568,Z568⟩,⟨(R u93 Z1489 93),Z5579,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),Z6658,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u127 Z3255 127),(R Z7489 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z984 u84 84),Z4955,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1761 u100 100),Z5694,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2512 113),Z6850,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3540,(R Z7653 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7830,(R u65 Z63 65)⟩,⟨(R u20 Z1202 20),(R Z5262 u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2035,Z5919,Z2035,Z2035⟩,⟨Z2783,(R (R Z7200 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z392 72),Z4350,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1409,Z5489,Z1409,Z1409⟩,⟨Z2217,(R (R Z6323 u16 16) u80 80),Z2217,Z2217⟩,⟨Z2991,(R (R Z7417 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z605,(R Z4591 u103 103),Z605,Z605⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5608 u100 100),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2329,(R (R Z6779 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3320,Z7516,Z3320,Z3320⟩⟩,⟨⟨(R u20 Z1002 20),Z4987,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1822,Z5723,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z6907,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3591,(R Z7676 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R (R Z5288 u79 79) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2840,(R (R Z7293 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u14 Z478 14),Z4415,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1425,(R Z5522 u100 100),Z1425,Z1425⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨(R Z3049 u124 124),(R (R Z7438 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z741,(R Z4635 u103 103),Z741,Z741⟩,⟨(R u93 Z1581 93),Z5633,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z6800,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3385,(R Z7571 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5016 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R Z5756 u100 100),Z1838,Z1838⟩,⟨(R u113 Z2613 113),Z6984,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3645,Z7719,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4104,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1347,(R Z5433 u100 100),Z1347,Z1347⟩,⟨Z2160,Z6130,Z2160,Z2160⟩,⟨(R u64 Z2857 64),Z7317,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z519,Z4499,Z519,Z519⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5547 u100 100),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2258 60),Z6518,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3068 60),(R (R Z7461 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z927,Z4694,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2472,(R Z6823 u88 88),Z2472,Z2472⟩,⟨Z3460,Z7618,Z3460,Z3460⟩⟩,⟨⟨Z1121,Z5042,Z1121,Z1121⟩,⟨Z1945,(R Z5791 u103 103),Z1945,Z1945⟩,⟨(R u49 Z2682 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3688,Z7748,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,Z7800,(R u65 Z28 65)⟩,⟨Z1169,(R Z5243 u79 79),Z1169,Z1169⟩,⟨Z1983,(R Z5833 u103 103),Z1983,Z1983⟩,⟨Z2769,Z7154,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z289 72),Z4316,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1391,(R Z5468 u100 100),Z1391,Z1391⟩,⟨Z2189,Z6282,Z2189,Z2189⟩,⟨(R Z2942 u125 125),(R (R Z7403 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z579,(R (R Z4558 u100 100) u103 103),Z579,Z579⟩,⟨(R u93 Z1494 93),Z5589,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6724,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7494,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u20 Z990 20),Z4962,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1770,(R Z5708 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2516 113),Z6856,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,(R Z7657 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1208 20),(R (R (R Z5269 u79 79) u100 100) u103 103),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2044,(R (R Z5970 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2787,Z7224,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4356,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1413,Z5495,Z1413,Z1413⟩,⟨Z2222,(R (R Z6342 u16 16) u80 80),Z2222,Z2222⟩,⟨(R Z2995 u124 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4602,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5612 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3333,Z7526,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z1006 20),Z4998,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1826,(R Z5728 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2555 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,Z7691,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4068,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1309,(R Z5298 u79 79),Z1309,Z1309⟩,⟨Z2133,Z6058,Z2133,Z2133⟩,⟨Z2844,(R (R Z7297 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z495,(R Z4439 u103 103),Z495,Z495⟩,⟨(R u60 Z1429 60),Z5528,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2246,Z6430,Z2246,Z2246⟩,⟨(R u60 Z3056 60),(R (R Z7445 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4651,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5639,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2384 45),Z6807,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3432,Z7582,Z3432,Z3432⟩⟩,⟨⟨Z1099,Z5023,Z1099,Z1099⟩,⟨(R u45 Z1873 45),(R (R Z5763 u100 100) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2617 113),Z7009,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3656,Z7730,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4196 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1354,Z5439,Z1354,Z1354⟩,⟨Z2165,(R (R Z6174 u16 16) u80 80),Z2165,Z2165⟩,⟨Z2863,Z7353,Z2863,Z2863⟩⟩,⟨⟨Z541,Z4519,Z541,Z541⟩,⟨(R u29 Z1472 29),(R Z5559 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2262 60),Z6542,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3076 60),(R (R Z7468 u16 16) u80 80),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R Z932 u84 84),Z4704,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5668 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6830,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3465,(R Z7636 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1139,Z5052,Z1139,Z1139⟩,⟨Z1949,Z5798,Z1949,Z1949⟩,⟨(R u113 Z2719 113),Z7084,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3707,Z7754,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z7806,Z35⟩,⟨Z1173,(R Z5249 u79 79),Z1173,Z1173⟩,⟨Z1996,Z5843,Z1996,Z1996⟩,⟨Z2774,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z323 u8 8),(R Z4330 u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1396,Z5474,Z1396,Z1396⟩,⟨Z2205,(R (R (R Z6303 u16 16) u80 80) u88 88),Z2205,Z2205⟩,⟨(R u60 Z2959 60),(R (R Z7407 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4567 u100 100),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5598 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R Z6736 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7501 u88 88),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u20 Z994 20),(R Z4969 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5712 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),Z6861,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3569,(R Z7664 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1216,(R (R Z5275 u79 79) u100 100),Z1216,Z1216⟩,⟨Z2070,Z5986,Z2070,Z2070⟩,⟨(R u127 Z2815 127),Z7239,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4379,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),Z5504,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2229,Z6359,Z2229,Z2229⟩,⟨(R u60 Z3003 60),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4608,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1553,Z5619,Z1553,Z1553⟩,⟨(R u45 Z2337 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3341,Z7536,Z3341,Z3341⟩⟩,⟨⟨(R u20 Z1013 20),(R Z5004 u103 103),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1830,Z5734,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3620,Z7699,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4084 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1323,(R Z5305 u79 79),Z1323,Z1323⟩,⟨Z2146,Z6078,Z2146,Z2146⟩,⟨(R u64 Z2849 64),(R (R Z7301 u16 16) u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z505,Z4463,Z505,Z505⟩,⟨Z1440,(R Z5534 u103 103),Z1440,Z1440⟩,⟨(R u60 Z2250 60),(R Z6454 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),(R (R Z7449 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4659,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5648,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2397 45),Z6812,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3437,Z7592,Z3437,Z3437⟩⟩,⟨⟨Z1108,(R Z5029 u103 103),Z1108,Z1108⟩,⟨(R Z1920 u103 103),(R Z5769 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7039,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3675,Z7736,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4216 u79 79) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,Z5449,Z1358,Z1358⟩,⟨Z2176,Z6190,Z2176,Z2176⟩,⟨Z2878,Z7364,Z2878,Z2878⟩⟩,⟨⟨Z548,Z4527,Z548,Z548⟩,⟨(R u29 Z1477 29),(R Z5564 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2281,Z6571,Z2281,Z2281⟩,⟨(R u64 Z3169 64),(R (R Z7474 u16 16) u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u20 Z941 20),(R Z4924 u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1734,Z5676,Z1734,Z1734⟩,⟨(R u49 Z2498 49),Z6840,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3501,(R Z7643 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z1144 u88 88),(R Z5217 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,Z5805,Z1957,Z1957⟩,⟨Z2734,Z7089,Z2734,Z2734⟩,⟨Z3715,Z7771,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7779,(R u65 Z20 65)⟩,⟨Z1151,(R Z5230 u79 79),Z1151,Z1151⟩,⟨Z1969,(R Z5819 u103 103),Z1969,Z1969⟩,⟨Z2752,Z7096,Z2752,Z2752⟩⟩,⟨⟨(R u14 Z255 14),(R Z4231 u79 79),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1380,Z5458,Z1380,Z1380⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨(R (R Z2891 u88 88) u128 128),Z7386,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z564 u79 79),Z4536,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1485 93),Z5573,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6610,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7481 u16 16) u80 80),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z980,(R Z4932 u79 79),Z980,Z980⟩,⟨Z1756,Z5688,Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6846,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3531,(R Z7648 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,Z7820,(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),(R Z5259 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2031,Z5858,Z2031,Z2031⟩,⟨Z2780,(R (R Z7196 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z380 72),(R Z4338 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1406,(R Z5483 u103 103),Z1406,Z1406⟩,⟨Z2213,(R (R Z6314 u16 16) u80 80),Z2213,Z2213⟩,⟨Z2982,(R (R Z7413 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z599,(R Z4576 u100 100),Z599,Z599⟩,⟨(R u29 Z1507 29),Z5603,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6770,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3284 64),(R Z7509 u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u20 Z999 20),Z4980,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1819,Z5719,Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6875,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3577,(R Z7673 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1267 29),(R Z5283 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2089 45),Z6022,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u127 Z2828 127),Z7267,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u14 Z471 14),Z4395,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5517,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2239,Z6386,Z2239,Z2239⟩,⟨(R u127 Z3043 127),(R (R Z7435 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4628 u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1565 29),(R Z5627 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2358 109),Z6795,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3375,Z7554,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1076 93),Z5010,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z5743,Z1835,Z1835⟩,⟨(R u113 Z2604 113),(R Z6971 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3641,Z7712,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4099,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1333,Z5427,Z1333,Z1333⟩,⟨Z2157,Z6114,Z2157,Z2157⟩,⟨(R u64 Z2854 64),Z7310,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4487,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1462 u124 124),Z5540,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2255,(R Z6478 u88 88),Z2255,Z2255⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z7455 u16 16) u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4679,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1659,Z5657,Z1659,Z1659⟩,⟨(R u64 Z2452 64),(R Z6820 u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3455,Z7613,Z3455,Z3455⟩⟩,⟨⟨Z1118,Z5036,Z1118,Z1118⟩,⟨Z1937,(R Z5777 u100 100),Z1937,Z1937⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7071 u16 16) u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,⟨Z3683,Z7743,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,Z7785,(R u65 Z24 65)⟩,⟨Z1158,(R (R Z5237 u79 79) u100 100),Z1158,Z1158⟩,⟨Z1974,(R Z5826 u103 103),Z1974,Z1974⟩,⟨Z2763,Z7125,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z277 72),(R Z4247 u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1384,(R Z5464 u100 100),Z1384,Z1384⟩,⟨Z2186,Z6258,Z2186,Z2186⟩,⟨(R u113 Z2921 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z569,Z4548,Z569,Z569⟩,⟨(R u93 Z1490 93),Z5582,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z6662,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7490,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4957,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1762 u100 100),Z5698,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2513 113),Z6851,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3542,(R Z7654 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,Z7833,(R u65 Z64 65)⟩,⟨Z1203,(R Z5263 u79 79),Z1203,Z1203⟩,⟨Z2036,Z5954,Z2036,Z2036⟩,⟨Z2784,(R Z7203 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4351,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1410,Z5490,Z1410,Z1410⟩,⟨Z2218,(R (R Z6326 u16 16) u80 80),Z2218,Z2218⟩,⟨Z2992,(R (R Z7419 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z606,(R Z4592 u103 103),Z606,Z606⟩,⟨(R u93 Z1527 93),(R (R Z5609 u100 100) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3323,Z7517,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z1003 20),Z4989,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1823,(R Z5725 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2552 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3593,(R Z7678 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),(R (R Z5290 u79 79) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6046,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R (R Z7294 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z483,Z4427,Z483,Z483⟩,⟨(R u60 Z1426 60),(R Z5524 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2243,Z6410,Z2243,Z2243⟩,⟨(R u64 (R u60 Z3053 60) 64),(R (R Z7441 u16 16) u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4636 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5634,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2381 u78 78),Z6801,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3390,(R Z7572 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z1091,(R Z5017 u100 100),Z1091,Z1091⟩,⟨Z1839,(R Z5757 u100 100),Z1839,Z1839⟩,⟨(R u113 Z2614 113),Z6986,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3649,Z7720,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4107,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1348,Z5434,Z1348,Z1348⟩,⟨Z2161,Z6146,Z2161,Z2161⟩,⟨(R u64 Z2858 64),Z7318,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z522,Z4507,Z522,Z522⟩,⟨(R u29 Z1468 29),(R Z5549 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),Z6534,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z7462 u16 16) u80 80),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z928,Z4695,Z928,Z928⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5663 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2482 u128 128),(R Z6825 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3462,Z7620,Z3462,Z3462⟩⟩,⟨⟨Z1127,Z5043,Z1127,Z1127⟩,⟨Z1946,(R Z5792 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2708 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3689,Z7749,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,Z7803,(R u65 Z30 65)⟩,⟨Z1170,(R Z5245 u79 79),Z1170,Z1170⟩,⟨Z1984,Z5838,Z1984,Z1984⟩,⟨Z2771,(R (R Z7173 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R Z298 u78 78),Z4318,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1392,(R Z5469 u100 100),Z1392,Z1392⟩,⟨Z2197,(R (R Z6294 u16 16) u80 80),Z2197,Z2197⟩,⟨Z2946,(R (R Z7404 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z580,(R (R Z4559 u100 100) u103 103),Z580,Z580⟩,⟨(R u93 Z1496 93),(R Z5590 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6725,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7495,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u20 Z991 20),Z4964,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1788,(R (R Z5709 u100 100) u103 103),Z1788,Z1788⟩,⟨(R u113 Z2517 113),Z6857,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R Z7661 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1210,(R (R Z5270 u79 79) u100 100),Z1210,Z1210⟩,⟨(R Z2053 u8 8),Z5974,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2797,(R Z7232 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4363,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1414,Z5497,Z1414,Z1414⟩,⟨Z2223,Z6350,Z2223,Z2223⟩,⟨(R Z2996 u124 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4603,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5613 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,Z7528,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1007 20),Z5000,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1827,(R Z5730 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2556 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,Z7692,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4071,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1310,(R Z5299 u79 79),Z1310,Z1310⟩,⟨Z2136,Z6062,Z2136,Z2136⟩,⟨(R u64 Z2845 64),(R (R Z7298 u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z499,Z4451,Z499,Z499⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5530,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2247,Z6434,Z2247,Z2247⟩,⟨(R u64 (R u60 Z3057 60) 64),(R (R Z7446 u16 16) u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z750 u13 13),Z4652,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1606,Z5641,Z1606,Z1606⟩,⟨(R u45 Z2386 45),Z6808,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3433,Z7584,Z3433,Z3433⟩⟩,⟨⟨Z1101,Z5024,Z1101,Z1101⟩,⟨(R u109 Z1905 109),(R (R Z5764 u100 100) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,Z7016,Z2626,Z2626⟩,⟨Z3671,Z7733,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4211 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨Z2170,Z6178,Z2170,Z2170⟩,⟨Z2867,Z7354,Z2867,Z2867⟩⟩,⟨⟨Z542,Z4520,Z542,Z542⟩,⟨(R u29 Z1473 29),(R Z5560 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,Z6546,Z2269,Z2269⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7470 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z933 u84 84),Z4715,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5670 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6831,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3467,(R Z7637 u88 88),Z3467,Z3467⟩⟩,⟨⟨Z1140,(R Z5209 u79 79),Z1140,Z1140⟩,⟨Z1950,Z5800,Z1950,Z1950⟩,⟨(R u113 Z2720 113),Z7085,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3708,Z7756,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3765,Z7808,(R u1 Z36 1)⟩,⟨Z1190,(R Z5253 u79 79),Z1190,Z1190⟩,⟨Z1998,Z5845,Z1998,Z1998⟩,⟨Z2775,(R (R Z7191 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨(R Z325 u8 8),(R Z4332 u100 100),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1400,Z5475,Z1400,Z1400⟩,⟨Z2209,(R (R Z6306 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 Z2962 60),(R (R Z7408 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4568 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1502 29),Z5599,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6743,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3279 64),(R Z7503 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u20 Z995 20),Z4974,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5713 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),Z6863,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3570,(R Z7667 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨(R u20 Z1219 20),(R (R Z5277 u79 79) u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u72 Z2071 72),Z5990,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2817,Z7240,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),Z4380,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1418 20),Z5510,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2232,Z6362,Z2232,Z2232⟩,⟨(R u60 Z3009 60),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4615,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z5620,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6788 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3352,Z7546,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z1014 20),Z5005,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1831,Z5736,Z1831,Z1831⟩,⟨(R u49 Z2587 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3632,Z7702,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1327,(R Z5308 u79 79),Z1327,Z1327⟩,⟨Z2150,Z6082,Z2150,Z2150⟩,⟨Z2850,(R (R Z7302 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R Z506 u78 78),Z4471,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1442,Z5535,Z1442,Z1442⟩,⟨Z2251,(R Z6458 u88 88),Z2251,Z2251⟩,⟨(R u60 Z3061 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4667,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5653 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2409 109),Z6813,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3439,Z7594,Z3439,Z3439⟩⟩,⟨⟨Z1111,(R Z5030 u103 103),Z1111,Z1111⟩,⟨Z1924,(R Z5770 u100 100),Z1924,Z1924⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7054,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z3677,Z7738,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4220 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,Z5450,Z1359,Z1359⟩,⟨Z2177,Z6198,Z2177,Z2177⟩,⟨(R Z2887 u128 128),Z7371,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z559 u79 79),Z4528,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1479 29),Z5567,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6574,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3183,(R (R Z7475 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨Z953,(R Z4926 u79 79),Z953,Z953⟩,⟨Z1735,Z5678,Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z6841,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3508,(R Z7644 u88 88),Z3508,Z3508⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5218 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1960,Z5807,Z1960,Z1960⟩,⟨Z2743,Z7091,Z2743,Z2743⟩,⟨Z3716,Z7773,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29263 ok29263)
