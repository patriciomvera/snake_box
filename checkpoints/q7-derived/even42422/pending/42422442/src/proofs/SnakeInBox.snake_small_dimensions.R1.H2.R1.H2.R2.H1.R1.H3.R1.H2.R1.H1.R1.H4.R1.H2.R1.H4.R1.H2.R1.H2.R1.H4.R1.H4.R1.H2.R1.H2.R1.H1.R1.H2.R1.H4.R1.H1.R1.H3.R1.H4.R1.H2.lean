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
private def s28918 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293511) (lf 1062958370958917680) (lf 90117)) (node (lf 59926672416805) (lf 7527082313574408159256) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 9298167925027583557696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 738667307924226060) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3473789) (lf 9076861041537218084932) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 963869282075574302) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771155) (lf 936833944040112140) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194609) (lf 7969930266636251168782) (lf 7584194609) (lf 7584194609))) (node (node (lf 30238650343447) (lf 963864889196724268) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 918828887084433452) (lf 516147) (lf 516147)) (node (lf 103971162662587912732344344) (lf 114359611818032) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 958521) (lf 972859988790083606) (lf 958521) (lf 958521))) (node (node (lf 319523) (lf 131954482479176) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1008905279020531764) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823844560) (lf 7969669054559328321544) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211543) (lf 9076689887159191650340) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3539279) (lf 1108013059601662000) (lf 1335443)) (node (lf 1062944631225090188) (lf 8855301930079440338968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523139655) (lf 1135039055815114824) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623227781164) (lf 7305793435686459179020) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 918828891447050372) (lf 954846689523949592) (lf 8560262142076933308496) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 1135012667535654942) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 1071941932995690510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506990739664) (lf 738671705970737172) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 963870386017198226) (lf 107214061289518) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 936856485035114564) (lf 1827037) (lf 1827037)) (node (lf 139104597410012) (lf 8560226081394077073430) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 8412526040113556504708) (lf 138546787237955) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 9298167918430513791028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 7231871349203642138632) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 9076861023945032040484) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 8560226100085774745656) (lf 11074117765)) (node (lf 91277957943850287122169870) (lf 1008889885857792024) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434569) (lf 8265105231896812109908) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167084) (lf 6051207674188580175886) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9530605704) (lf 107215269134366) (lf 9076897081329353392216) (lf 9530605704)) (node (lf 135801968320663) (lf 131948912164894) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 882790749182656534) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 9002839851673342902292) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972893705) (lf 1135006070465912884) (lf 5972893705) (lf 5972893705)) (node (lf 1135012671898681516) (lf 7896071250339426730030) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 761941) (lf 1062963871671484496) (lf 761941) (lf 761941)) (node (lf 925793) (lf 8560036937906308562980) (lf 925793) (lf 925793))) (node (node (lf 7046750245) (lf 1135030264486920288) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745223) (lf 954863182198456374) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 7231952413996934955016) (lf 15906676901) (lf 15906676901)) (node (lf 3506479) (lf 9076680881059448520742) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 8707755023276515573828) (lf 9597689991)) (node (lf 4362477613) (lf 918828887084204062) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 828747552714588168) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 882783596853985294) (lf 16040911023) (lf 16040911023))) (node (node (lf 3556941829) (lf 131954482479134) (lf 3556941829) (lf 3556941829)) (node (lf 4362543157) (lf 810742495758942252) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 1071946881670430756) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 8781695095570539806740) (lf 16577781975) (lf 16577781975))) (node (node (lf 972878684850651272) (lf 1008911880586788928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 532529) (lf 9298239972726016966702) (lf 532529) (lf 532529)) (node (lf 6375989279) (lf 639585917098639368) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 7969822192339821985828) (lf 3178761) (lf 3178761))) (node (node (lf 7046897673) (lf 774702703623634968) (lf 7046897673) (lf 7046897673)) (node (lf 5302231115) (lf 8265060184905422045248) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 8707754990291166740488) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 891813885987192880) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1044949469739221040) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 8264952076524132401176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871693) (lf 117653516173384) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 7674584201973245181964) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 107212584501272) (lf 9002947965552190685254) (lf 11476787339)) (node (lf 101716973740181) (lf 864791188308672542) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237829) (lf 1071941932861472780) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129454063665) (lf 8707908115977032499214) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751533025017898) (lf 1135001672419442732) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709622493337) (lf 130852286480432) (lf 123709622493337) (lf 123709622493337)) (node (lf 860249) (lf 7969822184643240591382) (lf 860249) (lf 860249))) (node (node (lf 1466531) (lf 112161125417036) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 8855355988668131672116) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 8781587017975575740452) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3375445) (lf 7674728341350577111096) (lf 872488965)) (node (lf 1433647) (lf 954846689523990552) (lf 1433647) (lf 1433647)) (node (lf 61028331806735) (lf 9298113888429124780108) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 7969885229540465754124) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863667727) (lf 1008913529116033048) (lf 8781695128555888640080) (lf 43433863667727)) (node (lf 30239992635415) (lf 117653516124190) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 85222083657748) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 9002749779680795328532) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910037) (lf 1135002774548742190) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 9298167914032467279916) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 1044942873944719428) (lf 1827027) (lf 1827027)) (node (lf 1139544861982818492) (lf 8707908120375079010326) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 56628540203047) (lf 1008922877850550356) (lf 56628540203047) (lf 56628540203047)) (node (lf 126458200121538) (lf 864791189248278582) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 972868784883105830) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 9002983986652628320312) (lf 13221798021)) (node (lf 131403384971407) (lf 8265096191712208519192) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716473473078771788) (lf 9298167936022699835476) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 9298240007367613317292) (lf 7231862345302922264590) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13959807112) (lf 10939383838) (lf 9076897090125446414440) (lf 13959807112)) (node (lf 9076626847213796245654) (lf 1080980466318344222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 1071941933532561430) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664330421) (lf 8707745989688981749780) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119307280507029) (lf 105564055601216) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309023) (lf 1008901980485648430) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 1062977065811017832) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 882795691481890852) (lf 3187075) (lf 3187075))) (node (node (lf 3825524745) (lf 783709901133430808) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 9298167919530025418806) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 8560117987306438590472) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375413) (lf 8707755006783841157158) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3457393) (lf 8560226106682844512324) (lf 10134610055)) (node (lf 11216124835161333678124) (lf 1080958476085461022) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1744981) (lf 1044920334828765192) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 9002839848374808018958) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108257235091) (lf 783720904101576748) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 8855247897879028072492) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348809) (lf 882796796832153638) (lf 53332287348809) (lf 53332287348809)) (node (lf 974965) (lf 738672805482364950) (lf 974965) (lf 974965))) (node (node (lf 1279072875734794252) (lf 1080969471201927232) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953567416) (lf 8264961099116549947444) (lf 12953567416) (lf 12953567416)) (node (lf 1843297) (lf 5534689829625983565832) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765))) (node (node (lf 3154485291) (lf 7895981166252251250712) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 963875879145553984) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 8560226073697495678984) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 1098979471933243440) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1044953867785797680) (lf 1597573)) (node (lf 90673421238059478307602444) (lf 8264961083723387158552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 1008922871206674504) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8560036924712169029644) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 810737553325326360) (lf 8781623065464292442182) (lf 1155085)) (node (lf 101716973625493) (lf 1135007169977434142) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 747682759824424974) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 6051207677487115059220) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84023517546408279781031942) (lf 810743601377476654) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548443) (lf 8265060173910305767468) (lf 1548443) (lf 1548443)) (node (lf 123159866687640) (lf 891813891691561016) (lf 123159866687640) (lf 123159866687640)) (node (lf 13872483031964266987576) (lf 8560172038198548529174) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 88255274414894044026257412) (lf 1008918473160097859) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 954875284410613892) (lf 1135006070466002996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876131) (lf 7305649318299359805448) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 8707836070477622345764) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 9002893914660080746552) (lf 4630618117)) (node (lf 26941189316623) (lf 1134990677303164952) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 9298167931624653324364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 8560226075896518934540) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593105864873598982) (lf 1134990677303123992) (lf 9003074071839315427408) (lf 9961593105864873598982)) (node (lf 93696104730989123407855638) (lf 112155421147166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 972862741596012564) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 1062930883168043028) (lf 2007157) (lf 2007157))) (node (node (lf 1677910025) (lf 954862087988478004) (lf 1677910025) (lf 1677910025)) (node (lf 8389107757) (lf 9297969756748374245422) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 936857582399258694) (lf 1728667) (lf 1728667)) (node (lf 16510730430) (lf 9076861016248450646038) (lf 16510730430) (lf 16510730430))) (node (node (lf 819750800901554310) (lf 1008923970718318659) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575395639430) (lf 8855301946572114755638) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 882780298319101960) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 8560118003799113007142) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 9003056044246666379320) (lf 2617319431)) (node (lf 1071952929991475342) (lf 9298122867041077215256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206733) (lf 9298239994716249522262) (lf 15101206733) (lf 15101206733)) (node (lf 110620845065368920025317422) (lf 8560027918612425900046) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 117653516083230) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 1135024762163740702) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 828752501791981604) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513849524) (lf 9002902902068126203924) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101715094446217) (lf 105564055650368) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581247) (lf 963865983540903982) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 1071986464089030764) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 1044925280483147812) (lf 3260675) (lf 3260675))) (node (node (lf 3288637449) (lf 918817891967811608) (lf 3288637449) (lf 3288637449)) (node (lf 57729259970569) (lf 954868679756546112) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 7969876220142187741192) (lf 7449927751) (lf 7449927751)) (node (lf 3506485) (lf 9002947947960004640806) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 8560262135479863541828) (lf 13355901063)) (node (lf 12148170899) (lf 95662746484766) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 698136016963354636) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 8560172033800502018062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136316053) (lf 94568939323436) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288719513) (lf 8264961094718503436332) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401625) (lf 1044926383417786406) (lf 5973401625) (lf 5973401625)) (node (lf 974953) (lf 7674584207470803320854) (lf 974953) (lf 974953))) (node (node (lf 532511) (lf 1135014321366990912) (lf 532511) (lf 532511)) (node (lf 581699) (lf 7822284277342989189172) (lf 581699) (lf 581699)) (node (lf 794705) (lf 7305577260705321746440) (lf 794705) (lf 794705)) (node (lf 3211535) (lf 8707745998485074772004) (lf 3211535) (lf 3211535))) (node (node (lf 11745452171) (lf 7084333434206809341976) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 7896161332227578953792) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161865) (lf 8560262102494514708488) (lf 7584161865) (lf 7584161865)) (node (lf 3195205) (lf 1044942872669356080) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1108004263508508720) (lf 1597575)) (node (lf 130303739076749) (lf 864774696573861912) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1080981565829988424) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722466349) (lf 1044912086343614476) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758472331) (lf 89620398800920) (lf 9003056051943247773766) (lf 13758472331)) (node (lf 6936804533563976614036) (lf 954868679756480542) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 891797947900542990) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990184) (lf 8559964871516177481748) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118207768879239) (lf 95668450951214) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466539) (lf 1080958476085739564) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 1062950677531951160) (lf 778323) (lf 778323)) (node (lf 2072701) (lf 7969885235038023893014) (lf 2072701) (lf 2072701))) (node (node (lf 810742502000967812) (lf 117653516173379) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8707601867903835865096) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 8707908128071660404772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 8560181064089500958776) (lf 10000343173)) (node (lf 61026049777679) (lf 8265060162915189489688) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1135024762163740750) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 8707908114877520871436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722761) (lf 107213926793246) (lf 9003056061838852423768) (lf 9597722761)) (node (lf 101717107859607) (lf 1080976068271767582) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 738675561106538518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 7674674278363839266836) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677893641) (lf 1008913530995081268) (lf 1677893641) (lf 1677893641)) (node (lf 16980123837) (lf 8264961095818015064110) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 1062958374113345606) (lf 6510321741) (lf 6510321741)) (node (lf 1024113) (lf 7231871364596804927524) (lf 1024113) (lf 1024113))) (node (node (lf 8486322024707295297670) (lf 1080987063388209219) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1080963973643829302) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1044909887320358920) (lf 15638241477) (lf 15638241477)) (node (lf 3522861) (lf 7969876236634862157862) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 9076897063737167347768) (lf 4764852231)) (node (lf 35737416622125) (lf 783720896249823262) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 698140414741495816) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 9076536752677232869390) (lf 16175194343) (lf 16175194343))) (node (node (lf 3556941843) (lf 123151745310750) (lf 3556941843) (lf 3556941843)) (node (lf 4362543159) (lf 6641611587432091074604) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 936838892849070116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 9002947938064399990804) (lf 7986667575) (lf 7986667575))) (node (node (lf 828746454143238280) (lf 954868679756505152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 8265105211006091182126) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 7969624018563054534664) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 1107975676205858852) (lf 3449251) (lf 3449251))) (node (node (lf 7046733833) (lf 1008889885857398808) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 1135012667535720512) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 9076680864566774104072) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 8707908129171172032550) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 8707908145663846449220) (lf 9740205143286557491204)) (node (lf 1482805) (lf 864790088797028382) (lf 1482805) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 85221546786828) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584194665) (lf 7969885230639977381902) (lf 7584194665) (lf 7584194665))) (node (node (lf 7822230218758660702340) (lf 918841537910636588) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717040857240) (lf 7896071249239915102252) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973385241) (lf 1098969578946330662) (lf 5973385241) (lf 5973385241)) (node (lf 7986815033) (lf 9002749780780306956310) (lf 7986815033) (lf 7986815033))) (node (node (lf 794649) (lf 116553870278723) (lf 794649) (lf 794649)) (node (lf 1630403) (lf 9298023803242437673012) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 8707529810309797806088) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326223) (lf 8560181053094384680996) (lf 3326223) (lf 3326223))) (node (node (lf 26941055131685) (lf 9297942723055982067736) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344237589254090412032012) (lf 8265105220901695832128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957033582820) (lf 9003056017858387312648) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162439) (lf 1107993268392067120) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 1071965570347876400) (lf 155653)) (node (lf 59926672416781) (lf 810731501045317656) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082885) (lf 9298239982621621616704) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 6789140486433576091660) (lf 16040960235) (lf 16040960235))) (node (node (lf 9814001136676590682123) (lf 3506557) (lf 7969930297422576746566) (lf 9814001136676590682123)) (node (lf 93091568025198314593337364) (lf 1008905279020367902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 972862741059141644) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722499121) (lf 8560226076996030562318) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47830836387863) (lf 1008900885470511148) (lf 47830836387863) (lf 47830836387863)) (node (lf 516139) (lf 963864884029227052) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 118757658394672) (lf 123709622509781) (lf 123709622509781)) (node (lf 7852597337) (lf 1044917583901753366) (lf 7852597337) (lf 7852597337))) (node (node (lf 1351843) (lf 138549404860488) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 1080962874132201524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843811) (lf 8559964864919107715080) (lf 843811) (lf 843811)) (node (lf 3277079) (lf 7969930278730879074340) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1071986461069115440) (lf 1597587)) (node (lf 1062952877763674252) (lf 9298023787849274884120) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523139599) (lf 1008918473160114252) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104396091627) (lf 7969876222341210996748) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 954870333587488792) (lf 8707836094666878156880) (lf 1171471)) (node (lf 9002857885867424645268) (lf 112155286896670) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 698140415546802196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 7305649324896429572116) (lf 1990771) (lf 1990771))) (node (node (lf 963870386017198214) (lf 1008901984982138926) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575925) (lf 8855401020266358947884) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 972885282054144068) (lf 1810643) (lf 1810643)) (node (lf 139104597409980) (lf 8707800033984021921814) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1368103) (lf 963886874261880899) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9298239976024551850036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 7305658325498614562824) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 828753594659766310) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 8707800052675719594040) (lf 13221601413)) (node (lf 91277957943850287122137102) (lf 1080947480969461784) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418185) (lf 8855401042256591503444) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 6125057700878335901710) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114358739894408) (lf 4832387102) (lf 8781713156148537688168) (lf 114358739894408)) (node (lf 7010591510958326464662) (lf 138546787237918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415315) (lf 891797948437413910) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706483601589) (lf 7305793440084505690132) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5973155865) (lf 864791188510081078) (lf 5973155865) (lf 5973155865)) (node (lf 4362592311) (lf 8265006131814288850990) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 1071971070926241872) (lf 8389369933) (lf 8389369933)) (node (lf 925761) (lf 8707610890496253411364) (lf 925761) (lf 925761))) (node (node (lf 3825606695) (lf 1135039058432458864) (lf 3825606695) (lf 3825606695)) (node (lf 48933166964745) (lf 1008906378532208694) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 7305739390291907379208) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 7674737338654227218470) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3309935) (lf 9002902928456405270596) (lf 10134560903)) (node (lf 7583703085) (lf 954857684640038942) (lf 7583703085) (lf 7583703085)) (node (lf 16309215443) (lf 882790748243132424) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 891790796242944014) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5704687637) (lf 138549404860446) (lf 5704687637) (lf 5704687637)) (node (lf 466997) (lf 7527082324569524437036) (lf 466997) (lf 466997)) (node (lf 48934106603593) (lf 1107975678689460260) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 9003056024455457079316) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 1008911876090257472) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 7084369478396991160372) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321431) (lf 7231763262812585050120) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 8560118002699601379364) (lf 3211529) (lf 3211529))) (node (node (lf 10920940896786177097736) (lf 7527046284777389129752) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 15772262603) (lf 8855355995265201438784) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 9002902895471056437256) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 936849882931986480) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1062963868517138480) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 8855247886883911794712) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323589) (lf 123151745400904) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 7969732107153134878732) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 774708756306296856) (lf 9076734941847163109446) (lf 13624270987)) (node (lf 134702322573477) (lf 100060390408222) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007239381) (lf 1098963530625744908) (lf 134705007239381) (lf 134705007239381)) (node (lf 7583965233) (lf 8781695092272004923406) (lf 7583965233) (lf 7583965233))) (node (node (lf 84022336846697872777953286) (lf 1080971124496269356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564861) (lf 918828887218683948) (lf 1564861) (lf 1564861)) (node (lf 123159866687700) (lf 134150821412912) (lf 123159866687700) (lf 123159866687700)) (node (lf 860217) (lf 8560117995003019984918) (lf 860217) (lf 860217))) (node (node (lf 1351717) (lf 112155421147203) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 9298077846437966217268) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 738665108900970504) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 9002947946860493013028) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 7969876246530466807864) (lf 1409359877)) (node (lf 26941189349415) (lf 963853888912949272) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 8855401037858544992332) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127639725) (lf 8560181039900245147660) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448981879698046982) (lf 1080953530968047640) (lf 9003056057440805912656) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 123151745351710) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 882790749048438804) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 8560036929110215540756) (lf 16577880275) (lf 16577880275))) (node (node (lf 13745439023113) (lf 98966985834548) (lf 13745439023113) (lf 13745439023113)) (node (lf 499765) (lf 9298239971626505338924) (lf 499765) (lf 499765)) (node (lf 1827019) (lf 1062957274601717828) (lf 1827019) (lf 1827019)) (node (lf 16577847519) (lf 8781695096670051434518) (lf 16577847519) (lf 16577847519))) (node (node (lf 88859811120685952352403462) (lf 1080980471888609364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117661100425350) (lf 7822284278442500816950) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047258181) (lf 8707610875103090622472) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 1044926379994775590) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 9076770962947600744504) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 8855392002071987912728) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078771784) (lf 9298239993616737894484) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1957999) (lf 7305649321597894688782) (lf 1957999) (lf 1957999))) (node (node (lf 13959790728) (lf 5235040286) (lf 9076870070726705397868) (lf 13959790728)) (node (lf 9076653869361651826838) (lf 1135023662652096542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 1098963531296833558) (lf 135804250415303) (lf 135804250415303)) (node (lf 134705544077493) (lf 7674737328758622568468) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094462601) (lf 105557948653632) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228243487) (lf 1135002771931070510) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 1071984265065775208) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 891802890870849572) (lf 3195139) (lf 3195139))) (node (node (lf 7046897703) (lf 810731499300306968) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 9298239977124063477814) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 8707691939896383438856) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 7969930279830390702118) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 8707800059272789360708) (lf 11208351879)) (node (lf 1466419) (lf 1135001672419213342) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 1062934733338279944) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856946257) (lf 7305793436785970806798) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283283) (lf 878297596391964716) (lf 117110136283283) (lf 117110136283283)) (node (lf 466969) (lf 9297969755648862617644) (lf 466969) (lf 466969)) (node (lf 6510288983) (lf 891803996086911014) (lf 6510288983) (lf 6510288983)) (node (lf 7986913385) (lf 6789140491931134230550) (lf 7986913385) (lf 7986913385))) (node (node (lf 2080563215) (lf 1080971125838446656) (lf 2080563215) (lf 2080563215)) (node (lf 12953551032) (lf 864790089333997620) (lf 12953551032) (lf 12953551032)) (node (lf 794717) (lf 6051198663690790535176) (lf 794717) (lf 794717)) (node (lf 3195149) (lf 7674728330355460833316) (lf 3195149) (lf 3195149))) (node (node (lf 11745468587) (lf 8264916047727113371672) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1008911876090347584) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 8707800026287440527368) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 891820483057057840) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1062968266563715120) (lf 1138823)) (node (lf 95119232770189) (lf 8855256894083166552088) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1080980466318344264) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930564993069) (lf 9002758782482003574796) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5167751181) (lf 810731500307120152) (lf 9002983994349209714758) (lf 5167751181)) (node (lf 134702591025317) (lf 105557948629022) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 85221681004558) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 6789077440436839301140) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615582834835) (lf 864786796906020910) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564851) (lf 8855355984270085161004) (lf 1564851) (lf 1564851)) (node (lf 123159866671256) (lf 936849887965347896) (lf 123159866671256) (lf 123159866671256)) (node (lf 1024123) (lf 8707745990788493377558) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499013) (lf 1080976073842098252) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 8265096207105371308084) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925351) (lf 7674584199774221926408) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 8781623046772594769956) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 9076680890955053170744) (lf 4630683653)) (node (lf 61026184060967) (lf 918817892102406168) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 9298239989218691383372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091597) (lf 8707800028486463782924) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745222795) (lf 1135014318682636312) (lf 9076861048134287851600) (lf 11745222795)) (node (lf 93696104703966975552176150) (lf 954875276826345502) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 1044920335634071572) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679221) (lf 1098959680723877908) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825410071) (lf 963869287243235380) (lf 3825410071) (lf 3825410071)) (node (lf 1024061) (lf 7084369475098456277038) (lf 1024061) (lf 1024061)) (node (lf 1663131) (lf 972886381565771846) (lf 1663131) (lf 1663131)) (node (lf 16510599358) (lf 9003083047152732979222) (lf 16510599358) (lf 16510599358))) (node (node (lf 1035927981531652258) (lf 1008923977362178134) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453701) (lf 9298023804341949300790) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 891787497708060680) (lf 6778560549) (lf 6778560549)) (node (lf 3440941) (lf 8781478932684030279718) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 9076843020541638803512) (lf 4764803079)) (node (lf 1071961176664260750) (lf 8855446045267516456984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948557) (lf 9298240000213807661152) (lf 16174948557) (lf 16174948557)) (node (lf 13503521126143398363182) (lf 8707601871202370748430) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161207443) (lf 117660831105054) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 1080987063388209182) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 828752499644497956) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 7969930269934786052116) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119307280490633) (lf 105558351306816) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292335) (lf 1008901980485697582) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 1099008061853302892) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1062939679261065252) (lf 3293443) (lf 3293443))) (node (node (lf 7046832165) (lf 83568118448152) (lf 7046832165) (lf 7046832165)) (node (lf 57730333810761) (lf 963875879145504832) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 8560172030501967134728) (lf 7986798663) (lf 7986798663)) (node (lf 3522869) (lf 8560262118987189125158) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 8707836088069808390212) (lf 13356032135)) (node (lf 16308936883) (lf 1008901980485435422) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632900) (lf 698139315498287116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 8707745986390446866446) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 810731505810817156) (lf 107213927022636) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 864785691287486508) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332425) (lf 1044926381270302758) (lf 53332287332425) (lf 53332287332425)) (node (lf 974937) (lf 7969732112650693017622) (lf 974937) (lf 974937))) (node (node (lf 794655) (lf 112163272884296) (lf 794655) (lf 794655)) (node (lf 614467) (lf 7896071253637961613364) (lf 614467) (lf 614467)) (node (lf 123710025179345) (lf 7674512142180183867400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244303) (lf 9002893903664964468772) (lf 3244303) (lf 3244303))) (node (node (lf 15772016811) (lf 783709903281045528) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 8265096213702441074752) (lf 59928820162573) (lf 59928820162573)) (node (lf 860233) (lf 8707836055084459556872) (lf 860233) (lf 860233)) (node (lf 3227973) (lf 1062957271447273520) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 1062977062656868400) (lf 1204363)) (node (lf 130304812884109) (lf 7822284261949826400280) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 1135024762163740744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 59930162339885) (lf 1098955282677366796) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11610988677) (lf 107212584845336) (lf 9076843028238220197958) (lf 11610988677)) (node (lf 9002857885867424759972) (lf 963875879145439262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 936833944174329870) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587536) (lf 8707538824106122330132) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782161559) (lf 107214061240366) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466523) (lf 1135001672419491884) (lf 1466523) (lf 1466523)) (node (lf 1007699) (lf 1071957876786708536) (lf 1007699) (lf 1007699)) (node (lf 8389566573) (lf 8560181045397803286550) (lf 8389566573) (lf 8389566573))) (node (node (lf 1026919682631049378) (lf 123156241842254) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 47834058006599) (lf 8855401024664405458996) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 9002749773083725561864) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 8781695104366632828964) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 8707755016679445807160) (lf 11074084997)) (node (lf 91276186993368266130636814) (lf 8855355973274968883224) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523156041) (lf 1080987063388209230) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590573) (lf 9003074034455920082956) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14026924173) (lf 98966985670686) (lf 9076843038133824847960) (lf 14026924173)) (node (lf 135802102669479) (lf 1135019264605519902) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511405016791359471638) (lf 747682760361295894) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 7969822183543728963604) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 1080962877555081268) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 864786790799114286) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 1071965573368102982) (lf 794717) (lf 794717)) (node (lf 1024097) (lf 7305658340891777351716) (lf 1024097) (lf 1024097))) (node (node (lf 3288653861) (lf 1080987068958376032) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852103) (lf 1135007169977581622) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 1062924286098276360) (lf 15638241445) (lf 15638241445)) (node (lf 3359023) (lf 8560172046994641551398) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617434119) (lf 3342701) (lf 7674737355146901635140) (lf 2617434119)) (node (lf 62125695688749) (lf 810742494416699422) (lf 62125695688749) (lf 62125695688749)) (node (lf 7718232147) (lf 738675560167014408) (lf 7718232147) (lf 7718232147)) (node (lf 132507192058031) (lf 747675606690611214) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3556974613) (lf 123158389325854) (lf 3556974613) (lf 3556974613)) (node (lf 466999) (lf 7527055302971760164908) (lf 466999) (lf 466999)) (node (lf 9076770979996205891734) (lf 1044925283906158628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798700558169410289718) (lf 8560262109091584475156) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 972861642219094152) (lf 954870336271843392) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543153) (lf 8855401021365870575662) (lf 4362543153) (lf 4362543153)) (node (lf 6510338127) (lf 8559919828922833928200) (lf 6510338127) (lf 6510338127)) (node (lf 3482023) (lf 7231952429390097743908) (lf 3482023) (lf 3482023))) (node (node (lf 3825606665) (lf 1080947480969068568) (lf 3825606665) (lf 3825606665)) (node (lf 99135754527527676485877828) (lf 918839882334961728) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 7674737322161552801800) (lf 15638257863) (lf 15638257863)) (node (lf 3473719) (lf 9003056034351061729318) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10268778631) (lf 3375485) (lf 8781695121958818873412) (lf 10268778631)) (node (lf 64325255864341) (lf 98960878764062) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 828747552983023628) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722695761) (lf 8560181040999756775438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087049461892) (lf 94568939372588) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897432) (lf 8265006130714777223212) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288969) (lf 101165472088112) (lf 6510288969) (lf 6510288969)) (node (lf 7986683961) (lf 9076536757075279380502) (lf 7986683961) (lf 7986683961))) (node (node (lf 794689) (lf 117653516124227) (lf 794689) (lf 794689)) (node (lf 1663171) (lf 98961281581108) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 6789077433839769534472) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195157) (lf 8707755005684329529380) (lf 3195157) (lf 3195157))) (node (node (lf 59926672416811) (lf 6715425574329711493144) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827885064449117683724) (lf 8855401031261475225664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638249700) (lf 9003074032256896827400) (lf 15638249700) (lf 15638249700)) (node (lf 3211591) (lf 936857579513495600) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3375433) (lf 1098987168514752560) (lf 155659)) (node (lf 59926403915789) (lf 7822230218754297856024) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 112155421147208) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 7231862344203410636812) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3539325) (lf 8560226107782356140102) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 1080962874132037662) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 1044920335097200652) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584161873) (lf 9002947934765865107470) (lf 7584161873) (lf 7584161873))) (node (node (lf 47832447000599) (lf 1008900880973979692) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 1008900880974020652) (lf 417835) (lf 417835)) (node (lf 119311441764505) (lf 127553751547952) (lf 119311441764505) (lf 119311441764505)) (node (lf 7852597305) (lf 1071939182068629526) (lf 7852597305) (lf 7852597305))) (node (node (lf 1368227) (lf 138546787188803) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1135006070465953844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 8707538817509052563464) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 8560226089090658467876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 1108015258624950320) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 918817891968155672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806791) (lf 1080976068271784012) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873101) (lf 8560172032700990390284) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43433863536651) (lf 963853888912908312) (lf 9002983999846767853648) (lf 43433863536651)) (node (lf 1499191) (lf 5235081246) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 738675560972320788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 7674584206371291693076) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 1008901980485607470) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 9298122878036193493036) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 972885279906660420) (lf 1810635) (lf 1810635)) (node (lf 139104597278908) (lf 9002947939163911618582) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 3691372583) (lf 963886881576763476) (lf 3691372583) (lf 3691372583)) (node (lf 98531217821735768159698950) (lf 864791188845625398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 7674593206973476683784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 882796790993518630) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 9002947957855609290808) (lf 11074183301)) (node (lf 91277957943849737030778894) (lf 1134990677303214104) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192777) (lf 9298122900026426048596) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 738668407435853838) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114358739894408) (lf 112155286855710) (lf 9003074085033454960744) (lf 114358739894408)) (node (lf 9076653869361651925158) (lf 963886874261880862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 1044920335768289302) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461525) (lf 7674728321559367811092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84122774184073) (lf 1008906378532118582) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 8855301942174068244526) (lf 4362592303) (lf 4362592303)) (node (lf 761933) (lf 1044953871208480856) (lf 761933) (lf 761933)) (node (lf 794689) (lf 9002758795676143108132) (lf 794689) (lf 794689))) (node (node (lf 3288653833) (lf 1135039060579942512) (lf 3288653833) (lf 3288653833)) (node (lf 57729259986953) (lf 8265105215404137693238) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 7674674271766769500168) (lf 16443547813) (lf 16443547813)) (node (lf 3309873) (lf 7969885243834116915238) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208302727) (lf 3342703) (lf 9076689904751377694788) (lf 11208302727)) (node (lf 62126769446957) (lf 963864884028997662) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 891797947497889800) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 1044913185855242254) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 138546787147806) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 7822230229749414133804) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 91269867372582) (lf 5973401685) (lf 5973401685)) (node (lf 16577650871) (lf 9076861015148939018260) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269899) (lf 1008913531800387648) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 819754093060210740) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843423) (lf 8559928836122088685576) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 8707691955289546227748) (lf 3326217) (lf 3326217))) (node (node (lf 10920940896786848202760) (lf 774702704026288152) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 13758980235) (lf 9298077853035035983936) (lf 13758980235) (lf 13758980235)) (node (lf 16577781959) (lf 9076689871766028861448) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 1044936275599491120) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1071971067906097200) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 9297969744653746339864) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 131948912164936) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 8560027917512914272268) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 774702703288090648) (lf 8560262136579375169606) (lf 13624500363)) (node (lf 103916265447589) (lf 100060793061406) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 698140415144149006) (lf 121510599237781) (lf 121510599237781)) (node (lf 111225344864161882050265136) (lf 9003056021156922195982) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 84023517438318590189256710) (lf 1135001675037114412) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548467) (lf 7822338316140471222316) (lf 1548467) (lf 1548467)) (node (lf 1008925627905638552) (lf 135250333057072) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 729145) (lf 7305793441184017317910) (lf 729145) (lf 729145))) (node (node (lf 3557138469) (lf 112163272900684) (lf 3557138469) (lf 3557138469)) (node (lf 125908377182341) (lf 1008905279020580916) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990885) (lf 6789140484234552836104) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 9076734923155465437220) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 8560172056890246201400) (lf 4630585349)) (node (lf 26941189349391) (lf 1008889885857742872) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197523471) (lf 9298122895628379537484) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091621) (lf 8707754992490189996044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961593097067773902854) (lf 1080971123154092056) (lf 9076843033735778336848) (lf 9961593097067773902854)) (node (lf 93694038668630720082395158) (lf 131948912115742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 891797948303196180) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 9002758786880050085908) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759301653) (lf 98966985883700) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107765) (lf 7084360467899201519662) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 1071964473856475204) (lf 1826971) (lf 1826971)) (node (lf 16577847487) (lf 9003056025554968707094) (lf 16577847487) (lf 16577847487))) (node (node (lf 100617059360903) (lf 1135023665269669972) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457193447558) (lf 7896071254737473241142) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693637) (lf 9002758780282980319240) (lf 7315693637) (lf 7315693637)) (node (lf 3375401) (lf 1098969576328527910) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1105927) (lf 3318163) (lf 8707908139066776682552) (lf 1105927)) (node (lf 855780147877691534) (lf 9298113859841822457880) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078755400) (lf 8855446079352376918102) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856700463) (lf 7674584203072756809742) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1543675923) (lf 13086867486) (lf 9076897092324469669996) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1008923970718318622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 747687708499165220) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980628) (lf 7969885233938512265236) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 119307280507017) (lf 107215269199936) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575607) (lf 8265060175009817395246) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 1099005862830047336) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 936838887815643172) (lf 3219847) (lf 3219847))) (node (node (lf 7046750217) (lf 864774695634059288) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745221) (lf 918839882200711232) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 7305793433487435923464) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 8560226090190170095654) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 9002947964452679057476) (lf 13355835527)) (node (lf 3691421747) (lf 864786790262095902) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 1071941932593037320) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946225) (lf 7674728318260832927758) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190661) (lf 810742501865848876) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 7084369473998944649260) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401673) (lf 936839992360697894) (lf 5973401673) (lf 5973401673)) (node (lf 7986913369) (lf 7231862349700968775702) (lf 7986913369) (lf 7986913369))) (node (node (lf 10551960982613777367054) (lf 1135012670153392192) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1597507) (lf 7527136372163099492404) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 6124985639985762959368) (lf 6510288977) (lf 6510288977)) (node (lf 3244301) (lf 7969876235535350530084) (lf 3244301) (lf 3244301))) (node (node (lf 11611234443) (lf 8855211858086892765208) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 1080969471202017344) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161865) (lf 9002947931467330224136) (lf 7584161865) (lf 7584161865)) (node (lf 3350935) (lf 936856480001851440) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 1071975465952673840) (lf 1204359)) (node (lf 103915460010125) (lf 864774696171208728) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 1135023662652096584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 828739301008605196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121270128132100) (lf 864774695835664408) (lf 8707908146763358076998) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 918839882200645662) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 828747553117241358) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 7305586274501646270484) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118207768879251) (lf 864786790463569966) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 9298077842039919706156) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1044936279022436408) (lf 761939) (lf 761939)) (node (lf 1007731) (lf 9002893895968383074326) (lf 1007731) (lf 1007731))) (node (node (lf 125906229502117) (lf 1135019264605519939) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 8855392017465150701620) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 7969732104954111623176) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 9002983975657512042532) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 7674737348549831868472) (lf 4630814725)) (node (lf 61026184060943) (lf 7822338305145354944536) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929432590) (lf 1080980466318344270) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091565) (lf 8560262104693537964044) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222791) (lf 94568939094046) (lf 8707908156658962727000) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 963882476215304222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 1062934734143586324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 7231952420594004721684) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972893719) (lf 1008905283517022260) (lf 5972893719) (lf 5972893719)) (node (lf 12953559221) (lf 819750794927980590) (lf 12953559221) (lf 12953559221)) (node (lf 999920077649821850) (lf 1044943975603830854) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 15973728446) (lf 747687701318516772) (lf 15973728446) (lf 15973728446))) (node (node (lf 1035923583015338118) (lf 1135024762163740739) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964805) (lf 954863182198407222) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 936823494652854280) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 9002839861568947552294) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3342691) (lf 9076861034940148318264) (lf 1543626759)) (node (lf 1071961176664227982) (lf 9298167903037351002136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16175079633) (lf 698134917183275016) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 8781388847497343172622) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 123151745048606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 1135030259721961502) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 882795697320525860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 8560226080294565445652) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 119309428007061) (lf 107215269249088) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564855) (lf 1080959575597367342) (lf 1564855) (lf 1564855)) (node (lf 1135030266232471756) (lf 1108015261108060268) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326211) (lf 1071946878650023972) (lf 3326211) (lf 3326211))) (node (node (lf 3825508361) (lf 954846689523646488) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852041) (lf 1008911876090298432) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 8707745983091911983112) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 8707836071577133973542) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3449251) (lf 8781623064364780814404) (lf 1122313)) (node (lf 12282388627) (lf 1080959575597105182) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 738675560435449868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584210993) (lf 9002893891570336563214) (lf 7584210993) (lf 7584210993))) (node (node (lf 954846693886673028) (lf 918828887084204067) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532897460) (lf 7527136367765052981292) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288981) (lf 1062940781927301158) (lf 6510288981) (lf 6510288981)) (node (lf 974905) (lf 8560027923010472411158) (lf 974905) (lf 974905))) (node (node (lf 6510092319) (lf 10939383880) (lf 6510092319) (lf 6510092319)) (node (lf 680003) (lf 8265006135112823734324) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 7969660047360073564168) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260687) (lf 7674737337554715590692) (lf 3260687) (lf 3260687))) (node (node (lf 8633859947400709554314) (lf 7822203197156533583896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 8855392024062220468288) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033582820) (lf 8707908112678497615880) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293509) (lf 1071964470836232240) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1071984262045827120) (lf 1335435)) (node (lf 846771849111306380) (lf 7896071238244798824472) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 1080987063388209224) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 8560117989505461846028) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758472325) (lf 918817891968114712) (lf 8781713137456840015942) (lf 13758472325)) (node (lf 9002857885867424759956) (lf 1008911876090232862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 1044920335231418382) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507124990160) (lf 9002686729286012026900) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 819738705199775878) (lf 918841538044854318) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1400987) (lf 8855392013067104190508) (lf 1400987) (lf 1400987)) (node (lf 1007691) (lf 891820488761327684) (lf 1007691) (lf 1007691)) (node (lf 114852565098911132447113276) (lf 8707754997987748134934) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026915284114751620) (lf 123151745400899) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 9298122882434240004148) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 747672308155727880) (lf 1925315) (lf 1925315)) (node (lf 3178785) (lf 9003056033251550101540) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 9002902921859335503928) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 9298077831044803428376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 1135030259721961550) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127393965) (lf 9076861010750892507148) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14026924169) (lf 105564055535646) (lf 8781713147352444665944) (lf 14026924169)) (node (lf 135802102669463) (lf 116553870327838) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 85222217875478) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329169461) (lf 8560117993903508357140) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972893717) (lf 1080971125033140276) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 7527136368864564609070) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1071965571220619334) (lf 6241820749) (lf 6241820749)) (node (lf 1024065) (lf 7674593222366639472676) (lf 1024065) (lf 1024065))) (node (node (lf 3825524773) (lf 1135030262339436640) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874311) (lf 8265060179407863906358) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1071931485487235080) (lf 16443613413) (lf 16443613413)) (node (lf 3408175) (lf 8707745999584586399782) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764917767) (lf 3162479) (lf 7969885260326791331908) (lf 4764917767)) (node (lf 4362477615) (lf 864785690750451742) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 747682759421771784) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 6789149494732342476814) (lf 16175194287) (lf 16175194287))) (node (node (lf 5704458261) (lf 131952334995486) (lf 5704458261) (lf 5704458261)) (node (lf 3825655833) (lf 783720898397323308) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 1044925281758674980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 9002983966861419020308) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878684850667668) (lf 963875879145463872) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543153) (lf 8855446057362144362542) (lf 4362543153) (lf 4362543153)) (node (lf 6376054863) (lf 6051171642093026263048) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 7305739405685070168100) (lf 3514795) (lf 3514795))) (node (node (lf 7046897713) (lf 1134990677302820888) (lf 7046897713) (lf 7046897713)) (node (lf 99135754527527676485877768) (lf 7822338327135587500096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 7969885227341442498568) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 9076861025044543668262) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10268778629) (lf 3416479) (lf 9003056050843736145988) (lf 10268778629)) (node (lf 64324987297813) (lf 98961281417246) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 882790748511567884) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129722695729) (lf 8707754993589701623822) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087250813060) (lf 94563235029036) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105565532881048) (lf 8855301941074556616748) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288921) (lf 107762541953072) (lf 6510288921) (lf 6510288921)) (node (lf 958569) (lf 7969741119849947774998) (lf 958569) (lf 958569))) (node (node (lf 1297089473536049176) (lf 123151745351747) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1728707) (lf 954862082686779444) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 7231799291609604079624) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277077) (lf 8781541981979301953572) (lf 3277077) (lf 3277077))) (node (node (lf 59926403964941) (lf 7084360455804573614104) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 9298122889031309770816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16108036326) (lf 9076861008551869251592) (lf 16108036326) (lf 16108036326)) (node (lf 3227975) (lf 972886377069330480) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 972891874627551280) (lf 77978150488493595035746308)) (node (lf 90671650296583557193433100) (lf 7896017195049270280216) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713566560397) (lf 1008918473160097864) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 7305649320498383061004) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3383707) (lf 8707800060372300988486) (lf 13624254603)) (node (lf 101716973740197) (lf 1135006070465789982) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 1062934733606715404) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584161841) (lf 8560262105793049591822) (lf 7584161841) (lf 7584161841))) (node (node (lf 47832446984211) (lf 1008913530458210348) (lf 47832446984211) (lf 47832446984211)) (node (lf 1007659) (lf 1080958476085690412) (lf 1007659) (lf 1007659)) (node (lf 123709622509721) (lf 129752774836272) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852466233) (lf 1098960780235505686) (lf 7852466233) (lf 7852466233))) (node (node (lf 1400995) (lf 138551552344136) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 8265060178308352278580) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 9002686722688942260232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 8707800041680603316260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3342673) (lf 7305793459875714990136) (lf 1089541)) (node (lf 1062952877763625100) (lf 83568118792216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523106831) (lf 8855392030659290234956) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873069) (lf 8707745985290935238668) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863536647) (lf 1008889885857701912) (lf 8707908152260916215888) (lf 43433863536647)) (node (lf 31339772698647) (lf 116553870278686) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 747682760227078164) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 8560027921910960783380) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 1008913530592428078) (lf 1253401) (lf 1253401)) (node (lf 532541) (lf 8855446056262632734764) (lf 532541) (lf 532541)) (node (lf 1810587) (lf 1044942876092203076) (lf 1810587) (lf 1810587)) (node (lf 139104060407996) (lf 8560262110191096102934) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 30239724199943) (lf 1008922871206674499) (lf 30239724199943) (lf 30239724199943)) (node (lf 127008023044231) (lf 7527136373262611120182) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 7969741112153366380552) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 936839987327270950) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 8560262128882793775160) (lf 13221666949)) (node (lf 96218744414351) (lf 7896161310237346398232) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226540220488) (lf 8855446078252865290324) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9298226494919463764140) (lf 6789140487533087719438) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13959807116) (lf 112163272884254) (lf 9076861061328427384936) (lf 13959807116)) (node (lf 9076653869361651925142) (lf 1008922871206674462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 1062934734277804054) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461493) (lf 8560172037099036901396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715094462613) (lf 1008913531129298998) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 9298023799943902789678) (lf 4228309039) (lf 4228309039)) (node (lf 1024093) (lf 1062968269717995608) (lf 1024093) (lf 1024093)) (node (lf 3162371) (lf 828752495148138532) (lf 3162371) (lf 3162371))) (node (node (lf 7046832167) (lf 774702701744472088) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852101) (lf 8855446061760190873654) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 7969822176946659196936) (lf 15369543845) (lf 15369543845)) (node (lf 3326257) (lf 8560181054193896308774) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 7969930296323065118788) (lf 13355786375)) (node (lf 7583834161) (lf 1008900880973791262) (lf 7583834161) (lf 7583834161)) (node (lf 8929188018558074372242) (lf 936833943771676680) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 8560117990604973473806) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190675) (lf 138551552344094) (lf 99516071190675) (lf 99516071190675)) (node (lf 532537) (lf 8264952087519248678956) (lf 532537) (lf 532537)) (node (lf 48934106603545) (lf 828753601303609382) (lf 48934106603545) (lf 48934106603545)) (node (lf 1112522164304265398) (lf 6125057705276382412822) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 172045) (lf 1080969474624847936) (lf 172045) (lf 172045)) (node (lf 12953567420) (lf 819754093462863924) (lf 12953567420) (lf 12953567420)) (node (lf 1827031) (lf 8707502788712033533960) (lf 1827031) (lf 1827031)) (node (lf 3358987) (lf 9002839860469435924516) (lf 3358987) (lf 3358987))) (node (node (lf 1400875) (lf 7822194189957278826520) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 954868679756595264) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 7969930263337716285448) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 1062950674377408560) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 1098992666072973360) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 7084369463003828371480) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 963886874261880904) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458493610) (lf 9002749775282748817420) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7453250302387237781643) (lf 878296495538143256) (lf 8707836089169320017990) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 1008906378532012062) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 738675560569667598) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 9076861011850404134926) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84023517546404981246148614) (lf 1135014320024813612) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548459) (lf 7896125292435443646508) (lf 1548459) (lf 1548459)) (node (lf 119311374647448) (lf 882806692436803640) (lf 119311374647448) (lf 119311374647448)) (node (lf 7047159865) (lf 7674728322658879438870) (lf 7047159865) (lf 7047159865))) (node (node (lf 29140078338053) (lf 963882476215304259) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276964839618) (lf 1080962874132250676) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876163) (lf 7231862342004387381256) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 8560262117887677497380) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 8707746009480191049784) (lf 1409392645)) (node (lf 61026184060971) (lf 1080947480969412632) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465414) (lf 8855446073854818779212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 7969930265536739541004) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961593105863866925062) (lf 1134996726496591896) (lf 8781713142954398154832) (lf 9961593105863866925062)) (node (lf 93696104730989123407855654) (lf 138546787188766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 936833944576983060) (lf 47834326425623) (lf 47834326425623)) (node (lf 1108019665060905138) (lf 1044916484390125588) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 48929945346069) (lf 98961281540148) (lf 48929945346069) (lf 48929945346069)) (node (lf 499757) (lf 8264952088618760306734) (lf 499757) (lf 499757)) (node (lf 1728715) (lf 936857584546742342) (lf 1728715) (lf 1728715)) (node (lf 16510730462) (lf 9076843001849941131286) (lf 16510730462) (lf 16510730462))) (node (node (lf 127005875364007) (lf 1135023662652096579) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 828737101985349640) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 7231952430489609371686) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 8781695115361749106744) (lf 1543577607)) (node (lf 1071961176664260774) (lf 8265105198911463276568) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353741) (lf 9298167937122211463254) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503521126143666995246) (lf 7969732108252646506510) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659219) (lf 116553870237726) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1080981565829988382) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 90170355744804) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 8560181044298291658772) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119309428007063) (lf 918841539252813888) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575599) (lf 954858784151945262) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 1108013062084804712) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 972867685371478052) (lf 3227907) (lf 3227907))) (node (node (lf 3825606693) (lf 83567715794968) (lf 3825606693) (lf 3825606693)) (node (lf 48933166948361) (lf 105558351347776) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535)) (node (lf 3473717) (lf 8707800042780114944038) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208417415) (lf 3342711) (lf 9076734940747651481668) (lf 11208417415)) (node (lf 12282405043) (lf 918829986595848222) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 1107970729612066824) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211049) (lf 7969876223440722624526) (lf 7584211049) (lf 7584211049))) (node (node (lf 117108257235077) (lf 864785697394393132) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974297) (lf 819749695013699628) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106505241) (lf 972868789379727398) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986913337) (lf 7305649325995941199894) (lf 7986913337) (lf 7986913337))) (node (node (lf 253977) (lf 1135012667535679552) (lf 253977) (lf 253977)) (node (lf 565315) (lf 864790089736650804) (lf 565315) (lf 565315)) (node (lf 794713) (lf 6789068426640514777096) (lf 794713) (lf 794713)) (node (lf 3162383) (lf 8560172045895129923620) (lf 3162383) (lf 3162383))) (node (node (lf 15772000427) (lf 9297933715856727310360) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1135012667535769664) (lf 59928820162629) (lf 59928820162629)) (node (lf 925801) (lf 9076734907762302648328) (lf 925801) (lf 925801)) (node (lf 3547567) (lf 972885277557686320) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 1098997064119550000) (lf 1335431)) (node (lf 130304812884133) (lf 7527136356769936703512) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 1008923970718318664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930605) (lf 972854491231944716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11610988683) (lf 878307490654584856) (lf 8781695123058330501190) (lf 11610988683)) (node (lf 134702859460773) (lf 105558351282206) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330671253) (lf 882790748645785614) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 7969669061156398088212) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615582834823) (lf 878307492130979886) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564827) (lf 1008900880974069804) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 1044936276874952760) (lf 761931) (lf 761931)) (node (lf 1007723) (lf 7674737329858134196246) (lf 1007723) (lf 1007723))) (node (node (lf 125905692565637) (lf 1135019269370642508) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 9298113875234985246772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 9076770951952484466724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 7969885253729721565240) (lf 9463472261)) (node (lf 61026049810447) (lf 7896125281440327368728) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644899552838074382) (lf 1008923970718318670) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 8707836057283482812428) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95667109314694) (lf 94562496643102) (lf 8781695132953935151192) (lf 95667109314694)) (node (lf 105015777091735) (lf 1008918473160097822) (lf 105015777091735) (lf 105015777091735)) (node (lf 103366625961301253300994070) (lf 1071941933398343700) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 7305739396888977145876) (lf 8389566517) (lf 8389566517))) (node (node (lf 48929945346057) (lf 1008905279020490804) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559213) (lf 7896026214343152943150) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1044943973456347206) (lf 1810525) (lf 1810525)) (node (lf 135255903944894) (lf 6789149506826970382372) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1035927981061849222) (lf 1080987066810892384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 1008906378532159542) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 972852292208689160) (lf 16443580645) (lf 16443580645)) (node (lf 3506477) (lf 7674728331454972461094) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617368583) (lf 3178861) (lf 9003083065844430651448) (lf 2617368583)) (node (lf 3288719405) (lf 9298239960631389061144) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 698136016694919176) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 9002749776382260445198) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 123156241842206) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 1135039055815114782) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 891802896575283236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 8707800032884510294036) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 954868685058244672) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564847) (lf 8855392014166615818286) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 1099009159217447022) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1098968476816900132) (lf 3350935) (lf 3350935))) (node (node (lf 7046897701) (lf 963853888912605208) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874249) (lf 1080969471201968192) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 9002893888271801679880) (lf 16040927463) (lf 16040927463)) (node (lf 3408183) (lf 9002983976757023670310) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899151881) (lf 3187075) (lf 9002983993249698086980) (lf 4899151881)) (node (lf 16308953267) (lf 1135002771930857502) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 747682759690207244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 7674737325460087685134) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954862087250813074) (lf 918828892922937388) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 864792845495992472) (lf 864785691690139692) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973385289) (lf 1071947981182058534) (lf 5973385289) (lf 5973385289)) (node (lf 7986815065) (lf 8781388851895389683734) (lf 7986815065) (lf 7986815065))) (node (node (lf 532505) (lf 5235081283) (lf 532505) (lf 532505)) (node (lf 1614019) (lf 8855301945472603127860) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 8559955857719852957704) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293455) (lf 7969885242734605287460) (lf 3293455) (lf 3293455))) (node (node (lf 1417261) (lf 8264925054926368129048) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 9298113881832055013440) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957033582820) (lf 8781695088973470040072) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342661) (lf 1098986069003108400) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597579) (lf 3490127) (lf 1099005860212703280) (lf 1597579)) (node (lf 1062952877763674276) (lf 8265006119719660945432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 1135030259721961544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016382146554406048989228) (lf 8707691942095406694412) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758734477) (lf 918841536568459288) (lf 9076861042636729712710) (lf 13758734477)) (node (lf 9002839869819446395028) (lf 1080969471201902622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 1062934733740933134) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124957392) (lf 6125057704176870785044) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 963853893275631750) (lf 95668451000366) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855787295240175770) (lf 9298113870836938735660) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 12765696389844770111562) (lf 891820486613844036) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104664527037) (lf 7969930271034297679894) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1026919682161262724) (lf 123158389325902) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 47834057990151) (lf 8855446060660679245876) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925283) (lf 6789149491433807593480) (lf 1925283) (lf 1925283)) (node (lf 3277089) (lf 9076843009546522525732) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 7969930289725995352120) (lf 10000375941)) (node (lf 91277957880799342247591950) (lf 954846689524039704) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843434573) (lf 1135039055815114830) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167116) (lf 6051198666989325418510) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14026907785) (lf 105557613084702) (lf 9076861052532334362712) (lf 14026907785)) (node (lf 135801968418983) (lf 123151745400862) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 828747553654112278) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664576213) (lf 8707691946493453205524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825410057) (lf 1135006073083625524) (lf 3825410057) (lf 3825410057)) (node (lf 16980091053) (lf 864786791201767470) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 1044949473161969744) (lf 8389369941) (lf 8389369941)) (node (lf 8389533761) (lf 7969741127546529169444) (lf 8389533761) (lf 8389533761))) (node (node (lf 2617548809) (lf 1135030259721961539) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453641) (lf 8855355989767643299894) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1098953083654111240) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 9002893904764476096550) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3244399) (lf 8560181070686570725444) (lf 4765048839)) (node (lf 7583703087) (lf 94562832187422) (lf 7583703087) (lf 7583703087)) (node (lf 16309199059) (lf 85221278351368) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 828740400520232974) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801155093) (lf 131948912074782) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 8264925065921484406828) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 1062939682415673380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 8707908119275567382548) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850667656) (lf 963877535526600768) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 532537) (lf 9298167915131978907694) (lf 532537) (lf 532537)) (node (lf 6376054815) (lf 6124958618387998687240) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 7674674287159932289060) (lf 3547567) (lf 3547567))) (node (node (lf 7046832137) (lf 7084324427007554584600) (lf 7046832137) (lf 7046832137)) (node (lf 1663051) (lf 7896125303430559924288) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 8560181037701221892104) (lf 16577847527) (lf 16577847527)) (node (lf 3522871) (lf 882806686598234160) (lf 3522871) (lf 3522871)))) (node (node (node (lf 83572078723204) (lf 3441021) (lf 8781713136357328388164) (lf 83572078723204)) (node (lf 93089501971846011145191444) (lf 954862082686615582) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530437) (lf 891797947766325260) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584194641) (lf 9002902898769591320590) (lf 7584194641) (lf 7584194641))) (node (node (lf 1237015) (lf 107213927071788) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 9298023798844391161900) (lf 499755) (lf 499755)) (node (lf 5973286937) (lf 108862053597232) (lf 5973286937) (lf 5973286937)) (node (lf 958553) (lf 882787994900496406) (lf 958553) (lf 958553))) (node (node (lf 303139) (lf 123158389325896) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 963869282075738164) (lf 1613893) (lf 1613893)) (node (lf 123709958062288) (lf 7305586267904576503816) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162391) (lf 9002902910864219226148) (lf 3162391) (lf 3162391))) (node (node (lf 26941055082509) (lf 810731500642664472) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 8855446067257749012544) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16108036324) (lf 8559964867118130970636) (lf 16108036324) (lf 16108036324)) (node (lf 3260743) (lf 1044943972181000240) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p28918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4343fe800510da1dcc0554137826e3bc40a5807f007200dc8fb4137826e3cf42ea805f237638248fa807f007247de75281671c1147d60a881671d490e561bb8394a37700dc05c807f1c9a46ae0b591aa826f06142ee81b723360aec09b43838706169c8dd51f3874202bc8cc87fca3773d7c2fd85d9237547c62c58662a3db1bbc7c54383870647ae79e91ed1ebd0e0e7ba91eb1c120e0c7af51ef8bee16940f9865704a50e0e8f18f6b006217740c281b504520dc42fe85fb0cca16d47c383f507061fd442687c51e9a080c1ad8268a3d73d7c8f58f3d23db070c7a651eb8bba06140da81b706a600dc7af807f0bf602e42db8f4d1c9a3e2c1ad91eb1de20b043778f8ca3d705ac54990ed05c629ea8f4c30f0499479e1a682c323cb0c341b151e38bba47323bfc8770efd10461bb84108b63124424985b11ed54786300861ea35b118429a48018b2e16640124413a35a2002208c0430825101e20884070a69133e2678534a3bf11c47c551dd8bba17ea2d8c5b11f15476e37a8f5e8827104c1c951d98a5615f2001c0031f09475e0c281b6a3ab176c8e6c5b90bf545a68b4807880071e847ba91cd1ebe000c8e9cf3d23a307147a641379f1600b63748f8c8007014c1b881850bba44fc0db8ef1054a0aec7c685d309661fe43ff887710c21d843c1802d1f0604dc03c8003021d00b6029802d026201e28e7c01b014147360ed8f4ca397180c32151c9857606da8e3c6030cc5471634785d70cc546f61bb91bca3871a3c33151c1a2c218fa8dfc2331e9945a68b487f0a37b011c1ca51bb8dea3e328dcc5dd227d46de2348491070a3daa016c027005a00ac7528f6b092246d61bb85b9072946ce00480190b86123c1ca40f980120054249829501f146c63788f8ca35f1b9c2ef8400a35b21343d451ab824e055c0a88f831d4a12ac066810ca35314ac20a44c98992131429a51618b361b3226ec37922c1136e26d852909b9469e0399116a34b14148d1c45d09b1468635285c30b49467e2378384a327170c247916290a30ddc428410d86e20e8c08691930ffd174e2e984b3074546760a683af80c601fa165c5e500ce0eba164c2c906260b2a8cdc5b70bf546664368772a32f0034004811ca32b002408f43a986f20ea28c9c8610f050a8e03683ac853f0a8c186829ea32315242b18578906701cc419518f89960ea28c6c5b90be9462e290812386aa1cca090c123002a048236ac18300820662368c2eb05ce27f2324c6d50b1a1b42322c6490b1619128c4c30b0e69461e44087b590d61ed28c2c6b70d762fda3dcc7ef0f71460e0f48240a303171c0d04487890e14d28bfc6a50d9d45f635285c30d9d45ee1a982c2a2f31a94369500da016403433390088373179c0dc4581861e0c541b3457f8b0214842bf47eb86121fbc3f547d990ea1f628bbc45f0d5d45d60c381ed004941662ea83a186e20e82825d0590e0a1c0c8255059a0b21c3c86046ed8dde1bb48235173830a178c2d2517181a61314233516f80fe45b603080c6a2d711fc8b1516990f21d8a8aed15d1045459e0f5824ca2cb21fc416c8751059458e1bb9161807a0e52439c5f3145d1d663ac8872a2bf0dbc1c1515d90ee1fe2749c139026204fc749515b996604e40948c6900c633128acc5d70be9455e1b785ab07920e0a8aac6a70a69454e3648724a2a3159c3728732a29f1b1435f85a48a2f0d442b287330bbe0ce42a687270c0603f2200c56522990fee1fd8517080145361a88734a29743e43ca51498e7229528a3c5530e4d03f639287270d4a16f42d240f781ee003407e436b830600ec2e28293033d0da61b5830b06d11d3602383908e97001c3a6874a89a718241f443b180e20de426985e5076145161ab8736a28716e41c751418b7617e289fc185057206da89ec3550e61125624284950a6944ee13b831ea273153c20d513786f2176c1d7513584de0b121d5c379075544ce1bb818300920092898c45d0a6944be0f5821c8ef721e43bd485d90ee2172650cca10a6944b62e38049072544ae42687f4a2531a9437343ab899a0eaa3d0c5db22491d5e3ab87a0811f0594047483f90c220fa893c379075544961bc83aca2471784890c5e9049d445e1bc9116a23f006c092511d8862446e3ad8796a233179c39b51178bd20eb288ac5e7036d444e0c281b8a22303a40778024a21f07ac129510d86f20ec2885c3790bd20ec2884c1850bd206e2883c7f30edb21b43b6510586720d9a40bc887102d1df6430877ca2071a9436647d38a96105a3afc75f0fa544062a690ff867a1c9a87ec8790fe120ce2f481b6903b221c419475b8eb620723d8c87d0f6143ee87b84be9077213c41d50f98eb220da87bc83b109e1f7287ac7d910ea206a879c7cd10ea1e22878c5ef031a3d42877c7cd10ea21fa2ffc1eb049d17f62fe85890bfd220e3ae888290d31d6c43450ed85e64342875c18703120c7a874c1eb04450a260ad828902bd439e1a190d68f0f21f43c347cb90fa1f2a872c37b06fa14d2871c4e508b211da870c2cf0561437e22c84b8a1bb0a1c86c50db84de43660f5833b063d435e13682b0a1ab03c40b048518b860e523e1c75f0f851d263a488510b0d1efe43587be8f77221c3dd50d388ba127a3c8c8870f211e664278798a1a30cd41b1478d8676087a3aec75d0f19433e307831d0a69) (q (ReplayFast.packedGroup 6 0x1fbc3c747e7909e1f9a40fc84f105d204e427881e8fdb213c40947558fda1d523e3c7ed0f8d1de63f687788ecb1fb43b24753909a1d4a3bbc84d0eed20464358810901321d440447cd90ea1f323f2c87d0fc91d4643e8750901b21f440647e9910e1fa2041c88701051f5644387d48f3f21843cf482590da20923b5c8790ed51d1e43b87468b0f21542c3484590a6161a28fc84b0a3d210e422851e9083211c28f47e99082147a3f3c8490a3d1f96421851e86131fa418447e38fca0c223b3c7e706111d463f1830881071d9c04140078ea2001a3a7c74f000d1d1e3a380068ea71d4c00347558eaa001a82cc5d500be109c1d04f8d8bc20ea207cc15501f13e2e281919085970de416542a386f20a8a7c4c18323013e1e1be91709f0b017c82c4f838aca4622269c37b09a51d361bb874c875701c41d54f7586ee450a7b5c5dd228103560b180d483eb061c0fa41b5830a06d20d9c18503650fa61bd83e88343060c0d0419f8306067a0cdc183033506760c1819c836306140d8439186ee0e421cbc377072d119e1be84668333060c0cc439386ee0e4a1c7c377071d1fe603787f89ebf01bc8dc4f4d86aa454279ec07322113bc61bb912c9d4b016402f8e429c9b10341c94e0986320c54162422785f20cd417d422184420c3c113486f8a3e0c2443788488b5700cc2d54d9380ce33662f091248c430de426582ca800b180c31f40039e9a000c00281c71e7900163108003000a3d7c43291b0882316fc2084a7786a6436a437c84f0fd12196032810e90bf00f48ce48378ffa466405847f9830a0b0488a47618ff221dc3b0812b00f120ce0c282bb0bce06ca415c7f910ee1d8403c410f830a043a3f0c5e5231d1eae43e882a8b570dbc2d5919e8f4f179c15d91288f07455429a80d308cd125e039910a890f125c243438586de0e12310c6211e991dce2ef91c6837301bc0c282c1037119460c286508edf12440aa850e8db7147c41b88751089194615c88328c9f01b488646219b26077c00144d1866a0d9a087c5e72391001638580039f0a00142ed83790006043c6c9402d82a21fc2001cf85000a176c1bc8003233647547c58f6b079e00b47c144cf89a2133a2c2c4830a690eb62a7849e836f176c088c379021f019c1d64005821e01347ba83711f0a06dc6c9806300ca01847788f3d1c9a06042ea80050bae17647c48f8d047210b425982ab022100167a681b71b2616147c280031eea47347b583b51f06055c2fd85b51f0e466c7c585fd021e018472680651e7a018c778804d0462104c7c4871b000a0a9417c82fb066a1c8c32e89f9020229da002c2310baa06040d587a50f4e21b443087730f0605ac00280aa882708c42ea818106e210b4209885f10ca21b43f687fd0f4a1de41d281ab021202c22c2c10f036e47dc6c94413885a18043368650836f3e140db85dd23a506de8d58f74822306ac20983a4821f3dd40018f85022216147c183c3076a06dc6c98f6b1e7a00f48e6818100be175403f85d70bb2049c0a581511f123e347788ea509520334155810f0f0621843d391bf0355169e43b876e8b0b0dc40018f851e9a46f40ab85fd19b201fc3328ea5001a00f401b8f6b1c12169c2e585dd0bae176479e8f891f1a0604119862100be3bc43f081ab0f561fb4432886f0c9e194c2c2839b0db51fd610185ad07ea47823f0c2a5023918860c0805d019a0aac25981ab0f4e21843c18129021d169e7c285fd0cca17ec8cd85a70b6a3e2c7c3820307ea1f843fa884d10b21c6c31051bd9e9a3e146c991bd0bba071479e51bda356364a8ddc01b016d46ae00183b91ed647347c2411182223dd266cc1530fe300e403f44a58b7212923f0c5b91ed6169c8ef8033070d16c62a4812d8aca15f2088c12d23d50016058800507360442123c005021504b60db812d1f0506de0018f85076a478c7b5412d836e3bc41238f850bba3d7c2d88d9323c617ec8cd8f6b0b6a3e2c7c387e100fe00e401b8ea5053e38248ef827b07ea04b450287f114011f867c58ef11c9a3d347af81531d4a0a7c0b5835b04f60da453c45b19e9a076c7af4247848e06de0db91db1f19129624891bc857f221c3f08308836f3e142ee8185058206da123cf850bba3d7c1238f8d233647b2123cf4d1f0a17740c28f5f094a478c2fd81b5036e466c7b585b5048e0afc7c58f870b6200e401b8ea5053e382411091df04f60fd41018ae315ca1fc62a7841e8b633e142da8f871f16163c7a68f5f19b201fc05c80b302a6382411080251d4a0a7c10180d523be09ec2308ae4894b3d7c0ed8d928007000c25280671b2601cc8e9402da31e00b2252c0031eea46ec25280651e7a01847268f4d046217540318ef1009a16c47c1810d826a04322d8cf4d1c9a3bc40b582310baa46ac0c089cf02523a942d881ab054a0be417d828f0f470d441b345b186e21e8c3d587a510f21fb443687f110061dcc1d180ab094e00042d8850ea3f70334097846f00660392252c4a50005474619d82a0894b129479e91d11b2547e6373858d0bf5477e2dc85b723be3daa8ddd1bb23ef01948f551b78b6a180c34786428b6316c48db51f58b36198a8ddcd931ebe072479e84a580d60322001cf850f42000a250c18510650e0e0a2807e826f128429184a480073e140018d931eea04dc1c1410d80b20dc4255816b0746) (ReplayFast.packedGroup 6 0x1df241fc5df044e0be43b786e70d5a0a822e7c5cf0baa3de2413cf3b077a3d023d3ce0d077a381a280c05d00061e9c280912d1c9e47b41dd8e4a8f4f214c01e878180ca01fa3bcc5d90bf516ae2e585fa8a03000c44391f71092214c01e85b907260fac8ef8ea7018e10442d583bb1e7e3e4420985011f2516ae0b5805500063cec9008f7b04621a0c08591fd0a03175c2fd410b816211243bc882680bb042c02e815302ae140471f8e471c8a0d6c2d587811ca217748cd829f1cae09ec1b48b6a8f03391c0ee8e448b57391c72281c31c85140602e815702a647dc0858887000616ac3c084270a0217748cd8879053e481c5bd45018006109c43c85008f033bbc7518f5d02d6467c2ee919b053e3dfc13d8a7a8b57055c0018e55084e21e43c0405da3ee017472588871c82393c255810b000615b42bf8c1680bb01748fb810b110e000c2d5887502a221943d3842710ee20fc7cb816b09662aa243bce4d181121d60018875084e21dc43cc16b154921de77588771dd121d67778f5d1e9605ac1ad883786d22a4a2d5c887021647dc02e80030b5605443d3842700b21ffc41f8f3f1e9e05ac82c8231106d20fe90480028fff109c7798ee70ada462482c47a79dde3a8c546816b0bb2466c8e681371efe3da42388aa68b5716ac43e8f608b57000c8cf92090a033bac77381c31dd101768fb810b018e00dc0938887000616ac43c8e411ca2393c72585cd095601741d187ff107e15b443a85011c9211b437b870f1cae39643d38e4690f316ac8fb810b110e000c43c8865151a109c6048e4d241212cc7cb4e4d9de612a477d4a8d9dde3ddc7c0816b155121e600187812406482472647819dd63bd40ee8ee88b5747dc08580c7006e049c44380030f02054443c8e411c7e39447218e4f1c96173c02f84ab0ada0e8c3fd87ff21fa20fc2d588751c9121e68fb810b110e000c8c7886d24121dea436cee71dea071c77447818f0221b47234781a3ee042c44380031caa47fc43092091dd51dee7c78f3f038e3d3a085c127110e000c43c885302a6055c8fb90e723223bb402a816b16ce2a3403285dd23ae466c152829f1eb6109c7b48ea31efe0334019827b08e2042c072877b0f013d6e1718a7c951b214c0ab815323ee2d9c776919102d6439c7ad8a8d084e467a546c29f16ce3bb48c8816b21ce2a342ec85fb0b1a1b9c8f38a9705be29f2546cb671dda46440b58a8c9eb7466c2eb85d923fa2a361648a8c96cf3d741d98f5a951b0b6c5464879910e000c43c8e4122d6455c72583bb1c9e054c0ab919323c638fc7238e57053e390c13d82a723d621ac5b3516b80ce44dc8ed4ea79e9e0eec7a54b3596a2042459a4879818e0ddc01b800323ee3a9c0a98151109247842dc8395072603a403d809910f206140124ea7a3ee031c01b8887000648340ab91931d4e16e41ca916b0a1246f25b3cb67059217648e651bd8b7246f401b839306ee05ac03d80990bf616642eb802523fa0354186831306c62a5c0bd8abea37b3bac77c86ef0bf6176477d4ea7a41a464c443800323ee055c14f9171239205ac75383bd237948368fb80c706ee00dc44380031092477c0b585b9072a0e4c90691eb23f948360ae88c900f600dc04c802508c20354186831304ea09c41b382f4a41721847b18f37038e3d1a776ceef07663bb2904c427095630227c0c4ab095a3e02605c8250fe5214e4298067226e302c7b683c91f1d21d6280870308d221d2903ce911dd609ec77c4e4d9c9a3d82902c1671d45480e7bc8f770e1e3d72900c56d1eed47fe7b08f8f03963cfa8fec429084e3df224cc49910a147de0339126a3db019c89b51eb8bae47328f0cf5d07763d828efcef307763bba8edce51225a055c8c98e470e0a395a753cf791f3a3a9c213827b14f9474e66b8534a3933bd41de8eeea37f05ac77a51bd8e0a3dfa8dcc16b1dd5221e44391b1806e031a8d5c5b523431a3c2fc519f9e763d740e18f4aa323392c1d98e489cab39547ae518f9ef23cec0e38f4aa1cf439c7bc83c91ed1302e1e983c71edd221e0318003110e449c03f919d02963d847238f5d0ada0eec213857f181546262fe87fd0cca209422551818bc244328b8cf63077a3d728abce51077a392a8a8cf4b077a3d428a1ce51079239228a0c5cd0d120e848ae844aa25b393c1e98e50a22b16d42fa510987e2455a873c3bd07663dba86dc5bf0725213e2e68689109d221e0318003224e4674443857f224e436c87384271c8a393c2b68c17038612a472187f91cb1439e1678f4b1eee0d6c2b6836917a9436e6058173154939567a581dd1ef139367c781dd1e9d221e001884910a6478c43cc879077621f67a781c31e7d21e67a581c31e7521de1ad8369179d21d61ca85c31cad21b6727870f1ca121ae21384251ca921264248f77077a3e3a430c8611ea2070c7a048618396077479a48558bc606d2429c8531eee0ecc7b64853878e0eec7b4484f87421ff4412844b109b15a4288477d9d4e0ef475140078efa001a425ca1f02e22762424c3d307763de23c1d0e50f05104e02b8412908f0ddc72647f58cda1fd2417c3772341174e1b885d28ddb1bac37645178a2e100238ec7130e3906460bf8190870f0dbc1c347ef85a2439a0d5c18103550e8e1b883a2874b0dc41d245ab879a16aa3efc7ef0fbd1e6e3f7879a8f1f))) (q (q (ReplayFast.packedGroup 6 0x175c10981ab074a094408289f2870b1fec7988e3d021a1c3c82a8157204a0e1485980bd1d1e020402a816b0e8e00240338065213e3f7411885d501561ddc0dd81c70f521f147d090c7035616ec2fe82a5033a199417d81f706b209a23a3c70f20aa38f401687a4870b10e4086870f20aa055c1c2803d22dd0e168128e3d0ff63cc4840836f00620fc442a8e8f010201543a3806700ca427c7ee83b3084e0e123a3c7fb1e6238f4086870f20aa055c812802d00fe3b9401d80cd1f4205fc0ff87470ed2025242ac10d0e1e41540ab87fb1e620184016807f1dca00ec094885d1f411fee0869025233a00ec42a8fa08e1f1fec8128d55039e070c7d0870f1fb91e9e2e2819e8d3717748cd456d8a421362086c10d00ce15b47d0803b0d36067c2c491248d37409408680670d36431c2b68fa100761e9c03f47b5867643a23d3c1dd038e41547ee82ef09411a6e0db810c8b4f045406a410d8b4e1a6c84f856d1f4200ec85f90251aaa16ec0cf833b0e1e3f742ea805f021a0ed41dd908121663bc405e80bf08a611447478e3d21d217e411880810bae432c21680af16a6466427487fd074904366aa856d1f421c3c7ee803b0b76067c812810d1d1e02e43d381c320a91e9e71e856d1f420a443d2c1671dc9043684f8d550ada3e843878fdd0baa00ec85f9025046204340e18f3120aa1dfe031814b00fd1c3e01d8065109d1c0e2dd819c8d3715b47d0803b217e06742dd85c50f4a431a2d3d0c70ada3e8485f8703219a1c3c1b590548adb42fc2b680bd216602e40c58221204a38f40ff869b0efe169a34dc06119b21e8481290b3219619dc863869b07a62c1a2b6d0250ada169e42a8f308adb3a3c85f85a7216615b486387b510f20eec3d347b5884e1e9a2b6ce8f00aa169c85990bf0ada05ac81283d310c6427c0338aa508521ed2431c42722811dfe07f90bf213e136c25583bb1605169e747818b217e409405f8e3d044207fc09a816b02ce3b944e38151039e4152123c0550b4e1dfc12380aa90c314a42bc485d887242040c590251c7a088420c81ff07e2278a42ac1d30376073c8638fdd1ebe4152429c2150331213e2ee85bb109b475c0da819f14ee0672424c5c7033d20fe19b8363104f0c5411148238b8e06723ffc03b03311fee38590c68f6b3364865403380660dbc066800723f51e9e0db909e8f4b1c0c866441f8fae0ac220cc4190a4a107a3bec24b0bc6444a2c2c24b10a9123624685848edf0bc41b1472b87d618fa107c20f0f6a1d9a2d5c26f053116a62f381b484ef09dc8bb450183e61692225c5930c7d02c602a80b08893302c02d43a38b5a02040188203012a441c8af43858462015c040803107e202bc3b885a70ed6208c04a8263088d0b2e2eb91aa816305ac058410b86aa0c7a07cc54d0e4101762a5841480030004032805d0ef903ae12b8f4a815b03ac06a405b80624422000c10b00ba221c001800123da02b472580f910d6390c2ea8e4100b6000c1658a2b074604a409a87fd1c7e393c41284a5109a39242fe86650d1e11341f78e52859712cc2558e591c9e144428785490e5615f207cc0ad000247b47258e43110e3904085805d1f0a1ff44128003144e04d41658e4e815b042c02e8887000603e42138385015a3b9a1c2c0f900060174443810b00020e140018427015b02b45134385a0b21ff441284270ffe0b2e2fe85110cca0b2a07cc05d0006221c085800123da03e48fe85d71dde05ac4e7919b026a3dfc7bb85fd0a22143c34785491ef61c8438d8aae81f300048f6888700ba042c777816b139e02b66048103154900060008e431ca2071c72240018006221c08591f710da015402e80c7006e463c905807f084e289c0b58129026a00047a08f35109e3cfa000c42700aa41643fd87fd21fa466405680b1000208c47a88ea11e9e03e47ab85a90a1e1dbc23483851e910b2e2b4844a82170174001810b0596390c032910b0b564642165c88702163904280805d0006016c16591ed1c9646442ea85b90b9e0fac3bc85110bfa473472c85690cca175c259886b074a457422442cba2ae39448a182cb232639643758e568217017408580650efb46c403f45ab807a01fa209c30b0599042e02e841323ee140444380030a2215a408583b30b56031c3d2877d1e711e9606380030766175402c8003084e05ac3be8f49046202c44e991990ffa1e941d2810503551df62fe91cd0822194e2eb869c8b9f00f42dc83928b57109c2fe86651dda3b9c01e85b9239a17541c985d707d63bdc224823910462174329410b80ba140420985cf0a22143c2a488870bfa47dc0018eef1e7605ac7a58231021610ec8fe85d70d1e15f48cd91cd1ef614ac7bf8721082a1c6c55d410b82d601542fe86650a2215a4001810b01621ddc43189d302523a8c3b78f6907de3dec2da868f0b56194c7be45cf882647dc44380030b9e3bac79b8b671eba46e402a803d0b72109c1c983eb018e3d1c20882311eca1a0c2b8810a8b9f104c8fb850100ba221c8cf8003084e173c099816b13a5173e0018eef1dda109c8c984a51d22481c14f813b1405104e8fb8003110e0174280886122e2472420984270be63de2209c16b104e173c02a90e723261df43d3841122a2463c11881c701623e648cc84130ffa1e947cd83a5035612cc152883f1f3d1df6873876f02ce) (ReplayFast.packedGroup 6 0x4822906c5630af93e862b28f9388aa15f21f6cf9307da3e84904c7431559481e0d6917aa4071d4c4224fa187da3e4c7d092018e7a2aba7d0cf9307da0cfc7d091ff82f62aaa8c7c6df0dc618c431385a4a31b01f406551518c0616f431f511b88a23a42827c2a5034a0b6c7d8916b209d3e4e1f68f3915253bee19b8366929b0bcc1b449498e762aaa1f6cf931e7205c450a8f81231e1384283850917a62f4422c854107da2f6419f854d1292202c41485650afa1c9c392843908a218443588bcd179e11dc1f0911a929325344a4881d231a2e9459dc54d067e15941aa87270e661cd4315915087db0fb439c8bd687db14245e885410a0e2f4c22c855f09c211548fa8bd906661ad438985650afa152c5e691fd105221ec239871d07de18441f6869d1082192c32e875b16763bec5e751fd8a122f442838bd308b2157c8fdc7e907c22f3a8fac33f1f4147ae228854b0af1476e04d91daa3cf07ac1ab8252a31f463c7c051e18a9a44728efc5dd0be9476e04b8024a39314ac20d51bf8b7e0e528dec28323771d7c41851b98ec601e28d8c16b086546ae2a68724a33f0f841fb51918a9215345e886b517b1463e88e854d17b21ce42bf845517ad463627085070a122f4c5e8855f02121b6486f51898a92142488e51718692157c08486d902da0ac48b7c7d90f2945ae2f181b29d3b04240718e9ca2bb19741ab824f22af01ac12951518bbe03f28a1c46101a945060df8faaa27f158c2bd512d90621d7c142511d8aca15ea88dc16707f9444e3c78830a21311542bf5107855a05ac11d50fd8ac202a40b650e78b82067a868c3371819433622e84d6a197088c10f872301361e9a863c173183d2ede0b98bb6a17f069415750b38afe427e22a845ea103158c283857aa0b301ec05b505587c210ca812c06b0049394e2c68e529fbb1ad435b8b7c8fb71efc3ed4fa18a9a3e6e31a87269f27049c7c987a31f093e5e88d84329f270cdc7c2cf8502ee05c44e74f85942a05bc5494f8182e605c45ea4f7d84da06943b387bf04793d8619c8c0c9eb717941d4445f88be3ce619b87a29e631584084839b223a05b277dc0a908653bd61508319043d391e04882209c7b0d442b28733235e177c8fa4c3f903a202a22fc45f186b0cd43d1445f88a2117c2a683390e4a1c9c2de86430b3a167c28b4c25905a11ca3c5c0930f1530361a78366971f120429a4b19873612f2439c5290af520262b18e4688bf2c64228864510e610e41a885650e6620246068c251c7a2e3c61f861d0f1630d42a4857b0a063bd435b91af07be1a9422f8d530a691e2e1c08eef0f160fea777c3290a7a024c5cdc0e302d120262b28b1910e611444048bbf171230cc136832f0a8e0b5438986b717361f443e6875d10fe1c74777816903fa1f8c1a48ab89ddf036c0718a3b1ca3309c6adc509179715242bd4b9b865e063414048098aca2c64439843907c220241948d5b1796150c30e8eee90130f845c18ba30a8a0cbc049861d07fa203c40a881110121e3c44081690e3a1bf437f86b5172a15242bd85090a06282c5cd813907360f726adc3e1163210e416a8ef5012630841a885650e6610042ef8b1910e611442fe818d0be6394470e8e0d05f2066c0cc8ef10b1a002401d8e25235e44946ad83cf0772141c8464e51817e02ec36a8d971ca23d440e28ad71e821fe48df4ef79f321b5471c4ef58c3a150c1948eef8d6e1c74440881101260ff2723c5030af52c662fe8b189bfb17740d94b1990e62c641b44b2b8f86208258cc35105f2391c5748b2b0d6e2c64583890b0802159439985df1bfa141c3f08b2322520e6c84c4dfd95d22cac35b857b0a92192458e84f7217121ce228834d0bfa393c1b38369066e0ce417888731bfa39260b78a689bfb11444398ee71bfa3922776c3fd0f1720443c54dfd8be637f45564e4988a219140b78aad15ae392403b861d1c7202fc6fa4eeb807601fa773c16f15713b962f2811090e719145058a3b14ae21cc4f686b7031a18748628f991d4f17140cd4ea39d0e05ac7934e9187d214d2747c88110220ff272cc21d03de18fa72bc04721b539562de86cf1ca7166c31f4e4f869a393617690d09c9701140cc4e49812629a2723c5f3160d39063ad84309c7f16ec0cd4e3d9632024c6124dfd82de21ca6aac071224d1dbe1a6876e982f16ec605c03b03391df6035877c981301a48dd812496f709043df876696cf15943994aa980da3362552c6930bf12a363ad88408b0b01ac2c24a778b361b4a515c2bf0f5e083242ec59523e9171e2e3885c944f43dc25c49f38d2646323d4c0450f51221e01f80fa848f05ac123487d80de44fa43cc835096921de0218390872f171c024839690eb021c26941f58c1607d2431c59b0b161b4a42ec0490729131e26384c10a692156248874c90a716e44234499808e1262423c043108d1fee1fe87c5902221023d4c5bb0f4b0a440cf477780e21e823b4c3e30c1d1d1e13782c68e1f176c15143a58a9a1c9a1c2c5db0bf50a362f481b4816302c46fe828d1f420744812428d816237f41468fdd038a4092146c0b11bfa40940ef90c7035716ec8ee410d851a214a058c385006e0434387905502ae409403f919d009a019c0328061017e3cc484f8fdd1d1e42cc2ea82310376071c2138fa1218e02c42dd8777233217ec0ce87a90ffa)) (q (ReplayFast.packedGroup 6 0x3be463a48f3876625ca45cccf306220c7411188f30a66058c29381651b32107445c88ff11d602f47768ef9833a060c2c7802491ff058c0b288f711f20092475c8eb07e60fbc63e48eb99020fd469048b9863a058c18b8165049a23ac45c802511f622d477c88f6917323fc47c88b91df302a464b83f518e13bb677681bb03a23172776cccd038a316a747ce8f03a6071c6664e8f99b606ec6784d9986220c74111816502c60ddc01285910a66149c1c9841b02ca058c1bb8025116a11440b9890299e70c4418e822311e6058c0b28cf519e600940c18d9899e70c4418e822311e633d46798d998376337a679c58f033923ce29981630a4e05940c2802506ee163c20e8cf3190e23cc0ce8cde91e70ddc695858f0bc607fc47c83f11a8223cc5528d4891e70de469c83771a560edc4794cf38a4e14cc1bb841d19e6080447c8e8f1b323a760e98c849b33149c2998377083a080447c8e8f18fa0fbc6cc8c809d1f08041bb83f507e634840e98d271b331a4c340890a99e7163c1bb8cf3040623e41fa819d19a933ce0ce8c7491d7058c0b288eb11d20092610c20118e930562a8833d22a5304e149819a981f196c892462f8c4a18bc2d24c078b7e16f424d4bd78c1214d25e9c1f104a52f461bb837b082914e629c9208979f18b431185a4979b1b0436385a4977316542c486d285ff1d6c41c42118a5e14ac26c420b84220bfc1054bb7a0d237a41dc9084976b1a448e54b7f87660f2c6e14b7d8a7e1af438e916516d50fb630283e886430c841f68f8496d711642738476906f150c747920087db0c8441b83ed1f012206192825911012bce6cc8f99039a3d0a570c06d09bd20462e281a084ab159c399425184aa0c5412843ed864220dc1f6817115e60cbc57085370a9615345e68bd90e26187440891910e3a47f443d481182e22bcc57085370a962f342a68bd90a922f44408857e910307a410648118c3a1c4c049832f08722f3c2b083e107fa202c40a88110fd21e3c440816908d64802570cb7d223a05c45798545065e14242838bd117a611642af8ae117b21c4c30e86b50e3a47ec43d4ae195e6024c2a283eb1f422f5c30c85650ee62b8421c8b6b179e3bbc1f08eec96fb05c45e6845102592d9622c87e8960f19744414b038dca43c2577c4550ee52b8619e87270e4a16f432186c10b26180c39a872f06aa1b9a441c3570e691dce2a6812c88bf158c2838578864320dc1f688830ee60c843d18339066a117c1b482f1059e11542bf85090a0e05540ab814f0c92032406580a30daa2b845778b7d170a2dfc5b286b502123be46c381d11e0d2bbe2838509031a2bbc35b86bb18292bbe77c8ea901c62ed40848c0e88bf0cd419c8321160e2e0c61082e3031a1adc22f8aef0afe1424609864901c63d9c7258ec095df0cd45c1833905e22ee42bf85090a0e05540a78c130c923a7460c4ae195de2b845818a8b84da45c253bc7d50f910c8653b92130f460c8419a90c715162edc5a4c2f106d12a2e5a486b70e260d2416a826d0e7630740c6854705021f243e682bf10fe07a4900871d1516301c308865d08a61a725ddc5e703652d2e35e82829613119406a4b0586721dba48cc3390e4d1dce441883707da2c143b988f311e21ce428b8b088ee72c1433290ef0e721dbc60685fd12320d2c12d81e90ee62eec2f781a506a210041b2864b22d60cbc1798cf31efa2e123b9c665181a15343b98726923701ac0d8477386a210042b287730e6524665a589191236145a8ffc0930419441e794816b1d1143c608d82c6a1df19942fe833506721ce45c28ef78bde098c44c81990daa011466ece1902ce3aba595c4510afd2c16582833916552c1666e87411609337666e86110c2e18640b98c07228e307a66ecb811dee199417982f10bfa2d245db8329069209b40b98c070bde098c0c68b2b181a451c545863903d2066c66e8aa29fbb1f341404ef79fba2e0416782f305e22d245db826d065219942fe83eb02e6024c60885ef04c606341088ef70f6619143e6855105021ac43924fdd9fba2d2435d8eef01c61e243e68aaa9fbb0bcc5c0c35106c92d260b98b8096571ce43a08c1e955f159c8a64aab865206341718284951705cc5a44a7782e62c12517c0a9144b0904595843293ff0d3c87649e1865e3bbc35e878f110a480244dc5bd14ee190a44cc26321e1220e41b8a8b110605bc44c889b0a2e1ce45184883906e0fb45458a2f08aa05bc4f0889911360cbc28b921b0f4604b45188a25066a14dc2a4861d13fe3f74514871d11063bba517c16f145d2a9e054917095470afc3d78208952717040cd4a8b82de05cc5164767834a1d9a4ffc16f13fd1d9e1a487e30ece1f643df910694f705b43cc87c0939f069411d4949859e0da241bc949059e47fc41b494987da47fc5499215155e2a9c90b8aad139e252252fd0ef0501273e4e78a5f06620da417982f114f62a2c136818d0d6e0a043e6887f2402486c5514aa7a42e2ab41f68a5f242a2abc198873b1556486c551854308aa04b42a48aa70d6a024c06e921da402220c0b4521b889e152c09648098a92202290cc26d05aa0a0290bd2150e722aba90ad1ff1526484e19c87a2a42307a412d820ca40318742a1871ca3ff48048ff41f9860a07e4140520987c20ff2900d2090a9a4802907c45909ca12e2904c12d08aa) (ReplayFast.packedGroup 6 0x317c01e885b19f9009e01381d903c20f140e68053199e33ec6728045021e32a46868761024e053c65e882b0ba51d8602980271e0e32f43b085d28ca30644682865110b2317a328c05b0322341401d8ccf0382194242cc1cd0ca3445c672405183260872027c05300a2013c67f8ce50ca232f2412c1e103b233ec3d28cce80b7016c0c88d050096216467e816502c6209445c8024904b06444128d0491730de467f885b876e0c8242cc5bf10af102c1c9405b832234140b1816500b60094412c183030a113666781c119c9016e68081911a0a31e4299852706ee33f420b83f1118e1a1402d87f3104a0fc41e48173089920061f888f2832306443ab87f7809616d42fa852d062e1a3c39a47c791ae05c44b0475782c605944004749863a0c5c0b285d70bba093c05b419180960644351c6950bf90646025819119fa16d4680838519fe1a6e1d983208747164c3234191809616d4024803d199e317c0df91dd19c9012e45c8191009633f4024803d199e317c0ec81bf1a0a478c672404b832231e468388b90096081466780450745012e293853306fe10740c88c791a0e0fd445c8311063a088c025803b008a317c351874919f607840e48d050d3633923a4c6a30b8a304a351cca906fe149c2988d0b09461d22025c5270a660dfc20e819118f2341c45c802706220c7411186a318be012c3ab8c5f199e075467d475787ea16b43ab812702aa051c6818cbd079e013c8b4915e8eaf0fd44f1807716011a8e01c83a382ce32a20c8c8b90322321c1d18c6b0b5f00e40b38cb487470644188831d044622e400780110746077c6a443a383a2337c2dd8533063a0c5c0e281db19ea34642ee81b507321694307858523dd09a60e88c6a8497020404a419187460c4418e8223117209a42d782030a66149c0c8837f07ea10745308311062e05c41b38af483230c4418e8223117209a41d181911e86062c06088ff04963bb20c8c5af007a00e40c88167195506462938533007a107401c803b040616b41fa8191194a1a8c657868316262c040dd83b3194e32b42f18c0f03691a8e1fa85270a66107466c8b01195a0edc65985d18d2617f20c8c5d1160200ec013807d13c6036c06e83870fee1d5c2f9819119b5174601e803b007217442eb919a8ba30c44293831b0a620a842518ae301c62c322d7cc55007a00ec01c8c2118ea074c64285d7233631cc63a8c7d0622149c18d853119160a842518ae487470e8c13486a303be32142eb8c851172003c0088311063a088c18b81c503a2076c63b8c750ba206d42dd85ae8d4723fc12581c518ed0e8e13488b90d461f1c1d181df193a23fc12581c519e10e8e0ef83a31a4e01243fac1d119b50e8e1dc83a28f8f33640ef8d348e1f175c4f946a38d4601d4776820311720c4418e82230a66058c293853102ca44cc02285bb083a076c3878c13094607146748ca719f20fd43a4c47116191c3e0e28ce68d4709a43518165049602da351c075018116be2cd91ee87470fd41d14399863614c40878cb684d322e4007801106220c7411185330a5a0c5c293831b0a62433c2d7824f0f8e07440ef81db0ba209a46708d4b0732346a2e8c31b0a6231d46428c7b073316ec2ee810f19c509a62938533117214b429890cf063a0c5c2d7824f0f8e07440ef81db11d610741298027001e004418882230732174413483f50e1e3472134c26919aa3474300c5bb070909a61018a610cda1fd4134885a8ba3336c022816719650e661cc8d270b5a1fd41fa83b910b244ac8af43998ba20dc410186010bba0e646688d0f0b7616b43fa83f50b4a215c47a86a30e910e662ee831b0a623d7c08783990b76338e2d28cb798261aba1ccc52d073214c426f8cd51972338c1fa84b3161d23ae0078011063614c40248cdb196e33423e3c31d062e16bc12785270a5a14cc29890cf1172003c008831b11d61f1c1bf8f4303a6073c6348c61196f17742dc810f0b4a466c35747c791d631541018311063a088c45c85af196e19b42998527083a318c3fa83f510b62984134c7c7045205c413448eb86220c7411188b9062e16bc12985330a4e00f401d841d184201f405e88eb14c205bc4f14ae588e209f45724cb7991231b401c8167196d3d0e7a18049007a316a7a1cc6300763352783c2b9232d16be2d78adb82ca187e05b80c08b5f3c1c2d78c7503a606ec6428f6718ed16be2938533117200f420e8311063a088c7838f7d184200f42d78cd507ea2b6c1198f43199916be01e81d3037616bc1fa8d271ece33a22d7c1bb0b5e00e43368601004e187c42d875700fa3d0c0c889e301b6329a7becce103a606ec67b8d4b1ecf17740da4f078a4e14cc0b281632266107445c803b06220c741118f0718aa071463b81b50bba077c6424f0782ca080c78383f515b63d0c05b8aa49e8714b418b911903693c1e63181c519d206d42ee81df1a4d22e645c8ef98a5a0c5c39a4c219df230846434ef983fe080c66f4aa5954a08d41188cf6954b14cc29685270a6232441198ca091ff059405b48b986220c74111853302c6149c0b288b91a0e31e477c8ccf11fe106c20e8377004a061467285990b2207045528d0491ff333c102816302ca23fc1fa8cfd06ee00942c883929df30c4418e82231b33058c0b28ef899e706ec00148b999e60c4418e822302c6059445c82010406)))) (q (q (q (ReplayFast.packedGroup 6 0xdc47dc21f014109a668388eb19be030c64380b904d123ae19088eb18d60efc1eb8d390c023522475c8eb0186321c02080671a720ef41d98d491a561c0c04f85ce91d7030c64380410306058c0b29133004a0de469583b31a7116be21c80c881870c840618c6b01222b72061c0c3193e0244552441b82c6059447540c3818631ac20d8429084e35446c98d388837030c63584390a66149c048841b0b5e019c69c88fb1a56019c69c83210b9e0ef46a448fb87e20ecc60245af818631ac21c85330a4e024420d816302ca23ec69583f1131216ba47dc091063a058c1888165116a44cc4c48225012623ea2d7c98d0b5e009256ec4390a66149c20d83d70796352469585b90726002402540c380ea028c048843901852b6e56d8a9702de286256dc17702e2274a552c0610095266e00480b692a305cc54a492180d602da48fcd05078a33fa464c2ab073310a42138d3a82eb23244a8817513350a36039828c855714cc29685270a62326c6508425193108ce64e81c7192103960728ce503be33c2072c1c5039a3412062c02700120c7418880c518ae01ac15580e504460e6462f40e58556009c0628c5700da01ac03485b518ba317c18e8317059631b412782330ef20392155c027018a315c0358c5d18be071c63440e598b23174632852d062e0c6c2988c6f059a137c25982ab166d001e00380e487331c0c77640c581460302013c04b018a0e64223802691ff31f464283b718fd216619087f790b21fdc1db83cd1a65216668e8d270782348a3fbc7f71a69215e2c785910049111e2df803d10ad009e223802711fe031448f803b10b2111c01383211d1e445c490491f90b2009c0b28163004a163c1bc8447123e03124f1cc7d1a1e059c1488caa923f071c0ee875700fe0c84490819f13c60edc674891f1a1d278e675891f1a2124860e98921076e335a48fc2ef23ad2166062891f116a216248fc447004e23fe0c181851d1d21662238c85018a058c0b28167196600e401283791a6a00e4693807f02a60c843fbc3b51a89111e1cc86a300950e661cc84470b0a031a223c7f7018a0e640c2802702c605942238d3f10b20de4012803b03a6000a42cc7f7088e34fc0628399030a22d4690885b1a5d111e0628399030a22d4025816302ca111c2e0803b033e1d5c01291d706f2393c48f88ff07e221644ba48ff86f223fc4bac8cd02e2255248fc5330a4e105c224c8c702e2253a223c027018a0e643fb8447030a22d418e8311043a445c2998527082e247c585892107e21122490cd2703a6335248fc85911fe0fc458083b3079234d247fcd1d084a34b2223c1f71002111c48f480180763662223c185116a23fc22383c9190a07fc66d4447830a111c88b8800888f22d447f844708933a7463a444783fe0fc466d8ce10892111a48fcc8103fe000a47fc9e318f923a62ee88b88fef0e642ee87f6917316d42fd40df81be2df2400c5330a5a149c2988c7f03fe474a3a4c60323890e66013839910023a3c299852d0a4e14c43d08748916b058c0b28377007a00923a4cceb0376474a2eac75722490e66400802712420c5c18e8749049a14cc47f83111002087445a80c5004e012c29388e9123e105c45c83f1073233347528c8f0baa109c040823123e5247e18b831d049a23a40b18165007a0094478897503fe109c64748e982c605941d988b9007a1d5c012859f15b6470c55288e9123e07fc43548b999aa325c67481ff084e08c456e47499002009c45c87491d1d2b6e188831b077a0eec8df8cdb1a8a123c24881ff1a9a32cc150827d11d91d2602585b50e92468245cc31d062e22e2490cc77037631d248ec03d072523fe48e8311063a200410e804b0a66149c1bb8417004e0c5c47f8921049d278e0ff8cd4923b0c4418e8801043a012c299852706ee105c45a8027062e09344f1891d154a24868db8e8e923b247449083f1084e325a4f1cc7718e2109c1188920900322d40b28163226614cc29384170306031401d802513c6009c02588010d3631f24f9c8a902de236a400c16502c6060c01d80250eae44cc2e0880119d2071c2fd8d2693c70de40628311062e31fc68e83f1118e059c0b78171195a227c4a7815106c523ae0c1803b004922d66768c81004e071c0dd81c31a7e000c68987a902ce32ba445c8b502de222a42ccc7f084a3222223c677084a111a2f4c77909b1031606280ca873307fc58040c5818a0e642f440c5818a2164634802702c605944758d3518d2349c47ac3b9064123ce0ed8d1491d744cc3fa48b9849e23fa42cc39900961a542da831d062e2b6c8ef824e90572bec0b98a5c8733012c34883990b6a45621ccc04b105603140138c690c0607140e881db19e2336c68a81850bc617046cc839900221692415c04b018a0c74188821d0d221704190816502c644cc66c876122b231a23b0c7610772456469a4761a2b2349a062c04b063a058c188816506423be40628761226608740c8476199b220ac1e883c50ec120ae63283b718c5031677c83211056319c1de80c518c920ae1908ef907ae0f140628d2e8c3f0c7418b8165016e448415145e9863a0c5c0b291250bd2093c30f476199b234720c8c5bf03211946247838e818b2aa406245d38b36191a0c8c40b1769016e3019172804f009c0c887091a09009e0c88d051a06016c3288cff004e) (ReplayFast.packedGroup 6 0x17041198027001206740fb82ab033e0a4c14880e500d601bc026831d0a5a0c5c298804f03be34d46598c85198a3274015812b00f200a409782531a96137c6a78235089901e60408d350b820c44293842d084e352c69f86030d221c9431f83eb081602543b0876b2371013e0ba803301ca014c119802700d61704004819d03ee0aac0cf8293052201bc02683110a4e247c67f8c93009e32a463c8cbd010210b4213802b0256342468080790c061a443b1876b0e4a1cac04a405380a634140ec8cce80a7077c3fa403382ea00cc0628c5f18d208cc0e98c5a8053180c0ba831b0a6203942f182ab10fa013c0ef81d11a6a32746628cdb06e2014c2e08233004e321400c8009005202048b9819f033a0a4414981f719661abc0668833045202bc3b891990ed61d2c3fe824b0b0617541f58ef11a4d013e0ba82ab123e32f467f8d05009e07642e68ccf074217041198803004e31e43b28009005201e4412812b19510aae15581e103be33ea155c8f31a0908ce02082aa82eb14b418b82cb0e6904be18e83171066455c08740c38be60c82019c17500f605d4033806500c20c5c019831106c611bc56d80c3046604bc20d842d19ee072c6a5412f9a2a0b3467d40c382ea019c296806108de030c18b831d00ca0934019831b10b20b0c2988695222a176426f8399197e32546738d11025e346a1ccc52d10b205d4033853101861a5488a85d909be0c8418b803306220d8c0308adb00ca0e6464881c3192511be18b803306220d8c56d860301861a4418b817500c20c74032824d00ce216429685310cc609a42eb84df064205d403280610466030c223806700660e6468a8d11076e343a1ccc17500ce019442c841b0bd20e6c0b5813313ad030e18b817500c20c74032824d00ce0024019831106c62b6c06382ab01860e643a488c8873333b468981c31a010aae2e08219033905d6013803700fe009c01b86a30eae1c0c18b803306220d8c0b1852d0a4e059445a8025030a030c05f85f908de1a3c2be87a102ea19441558399085a350a45ac027062e00cc188836306f202fc1908651116a0e6c4ba48cd82e2233245ac527116a234c22f88db82e205cc4b248d382e2257a45ac5270f52117c469465180661944688485982c605940318027006e1c0c46d80c3030a22d40128379075e053442c48db80c6009c01b86a30eae17ea3d4c8c102f6236a328c5330a5a149c2988cff004e073c38191d28bd332ec0e18cbc883733ac0e18cfe859b07740e38ce6806714b4298803302ae052c47d82cd030a043c45a84d911d2442c42c42cd8066052c0ab852d0a620b3420d85b50bd247b220dc8fb059a0de420d80c2859b23ec166846f8172009a166c8fb00660b342da877900fa1d5c88a868f0f510b36019814b0a5a14c40ab84d711f6058c0b288eb06421fdc2239133000211bc32883bb059923ee03d803291d733c46758cef10af0f0419047a9862e14b439b412f847210b459a8a7080670c7418b85270a6200cc42b806100ca019c031824d197632f46468cc3038e06ec1188cc519720b2c60b87a906d633240978ca31996128c2168cc108e22d3a42bc027100300dc03f470384322002019c033001200dc01346a382c6059442b46519a8a070467742cd99da070469f4033806603fc1888317063601fc03280c30b6a1de4166836705f511362598b5081873a3c2268d04806700cc2e080c3033908ce1198c9284d3177c331412f8b9e18dc2fe40c3843245b40134033888e02fc013806500ce030c2e0819f052200ca061c6a31d1e0c846828ce504d20edc2374033817e009c0338065017a111c16785270a6217041b5819f094600cc0618ca71952071c3518cb2818703fc29685310a1e137c3bc832102ce23fa019c027009a03fc296853109ae04bc0c080331962059c641403384f2030c64c8d1d195a31fc04080328187030c6558601876a0c82061c0c313c511be69a81c119ad09a666a81c11a4d04be2988527093a14b407f84d719de33ac6748ca7018712ac237812f148d012e0618d41009600241348d2b0642180467a8703193e01b40308d3918d60f146a488eb0ca11c0e3008cf5064209a4695804b0012030c6a0831d06220c5c18d80a30e06331c031807118d634e41e283c31a92351c42984a5236632d46a988eb19be0894150827d1a0e09341188c2115b123ae429831d0622088c41147038146180467a82691a56012c00480c31a820c7418883170e0631ac05f8d07049a088c118882302d6308452c47038c0233d40e28d068c030c841348d2b009601cc0328d3918d60f148f18d4884d30c841348c6b07a20ee46a48d390c02012c00c8009131a33d4328c1bf19bd09a60258009063a0c4403280671a720edc6a482690e06088c06180bf1a8109a667a8cdf0376341a025c269009510362e1865084d309a46a480c31a820c740b1831102ca02fc635832107a234ac8998043081a23ea2eac3b9074116be24786d284d3030c6a0826918d61e8469c802710a623d46954269817e012a061c32104d2327c0618d39084e16bc4c488eb19be0c4418d83bd077635246a39193094a354c1508cb504fa29f4496816b116a018c66340c39312030c64380430b5e019c2ea45af84d216ba4c6c16302ca06140398024931323ac21c85270a66105413480c3190e032418e831102ca)) (q (ReplayFast.packedGroup 6 0x34366868da703763652686c1d1038a3cfa685c393001e169204ec09d00490b0e1378355058502b613880ac8b4f09c42d343a38b120e8a672c29119c934263619176971f0c4c8bb448b89162e3a3abc33b0ead22f60b988bc9a0f23bc12b89129a0302840654cffa10642841e28de692a305ec4a84cfd86763bd267dc7130fc933e60b9817b02f2273267bc5bf071d33d6189830b0541336e13882a099ab0b9c66a4a5994b2336a62cc0270a69078627e84eb09ea291a085c26f021507560ad829102bd072e0ea81cb19ea07040ec8c58839707540f081cb18b133d66c681cd1e6d075667a8cf7037a075462c4cf79f6206fc6e44cf59ec63d040e48d9699e333c467a81c103b2369a67acd95039a3cfa678cf8f1be206fc7e942258676010c023822499df0c6418782a099db33b47d18fab03c23672676cced1b72072c6d74ced839a07247f24ceb8b2a119a674c27101ce0352673c5bb0ef12cd6034806b166933967788293026d1fd687587f5063d338e03380c899c316542c486cc99bf18746394cdb94da095c52e4cd79c2e08147a7434386860aba66ac2db151133461a390be94b309741308a5891930a743528c75119133362ac84b4906f18741988836999716842cb86e69993005400480fa998f157c084816c998b38740b38ebc847b095c0f4823c99770e9454986d508313126533816f13d5208e2a8914f0e4904060808822904b20946248ba0904b1adc65d4101820220925dbc5f3176d330e2b38734998345e43994cbf9d4e2a4c3904b9b865615045cd4cbd831a2c9a65dc6b517250c8e1918282997336dc6dc83c11b651d460f483290ea132de196871c858b1e4c3cb87510f7e09ac162823a996b15445f94cb1867e0c7a657c21d195b180c2e0863e98931aec62446a98d521b3a655c6e523490ad619f82b4992b038c64a4ca98c661c82653c1fd057d1ae67ee87e28d67287c3a18a528b0f1acc35c85868eab038c35d82828493068c051824c83eb0c7c12481f481b303640708754994b17041214ca384ea0c7a650c21f00820c0e2dd819e848700ec0cf423f84860c0c11f4c9f8b7608825a5c0e31695327601c80f2993716243674c99977645ac39b48498092212264bc5b70d9d0b7e64b8b6905be2eba64bc2d305ae2dd264ad0f305051e9e111821f00821e9a649c37d06ee126a648c33d136d196e32f865a991f002407a4803867a200c3944c8d853a011414d4c11867a1b242a88728945b0d4c72644f9945a13fc27c8c10945b292427b8a2c991716ec2db829e820304140808acc9913166c2c986e6990f061c0c2824e990b159c39b4c839fce3d1c1028e14990345bc1564c7f98fa01bc1264c7d84a6093463dc5e323ad1cae4dd872a98f3153c89841f5811207d263bc4f9188131d614c85c505391cae3958c0098e70cc41068c71a30e1c72401c29b0b82200a637cc5b220531b601c80f4858b068c1624c6b8352069c90149899312081a633c1e9040d262606b898898c718448a34c618db211642728109097131760eb8faa98b716f42db869698b3367c6c481d71b51315e290849c981f303c7a891411b71303e60781cd03b23cd262ac06100ca0932610c117240d0a2e18c828b043d304e17382eb143d303e6c581c11b392dae06e8b6a980b0b6c1758a1096fb0cec363863b0e45077e0ed81df038a3ec25a8c1c31b412d3e2b3888285570aac6348c5f03ba318259bc3b71bb52cd613782c2823b018c08e4b0b834a0b6c7d14b0386320872580c5d90e612b96233853495bb45ac5dd87308b5301942d44ad984a609342f18aa580ca475a333d0152022199c80947e186ae1f82273c4e721bd29f639e8b5e8fc3198432f87e094e318dc11049bb8e7a26ea4f1d0e501f926ee3a18c52936f18cc8a3498d8a46135a4c4c18b053d25d60c487f4925b07ac1ab865d05661dc42f385fe923f14848e448ff83de0c7a469c7d50f76069416b88d291f719345f548f382c609c486c48eb9e9a2fe2474ce5f12363e8a469d0bf060b0c1411d45558aaa14d2464c6cd053922d62c491f090b30c64187831d0a012096527810913b1208e5088bc502062a3a357c2730d5d200e14d829d008a06723fec9b7137616923fac27100491f8619d90d921d609cc2d246578dc6195a3b8c24f0ed6094a280d0eb0a020c7a3b2c3450ec91dae03591d68ecb0d0c59c476384e60c7a3b0c58d0b121b9a112c22505411d5e18f90eb03de16923a5c19504411cae39c8bfe8e0701940d846f983d60cec01990dd0439196e33085a48caf1b7c2d246518e7a2dd231ec65f0ed117a632e86988bab14bc20a4225863208922e6c7ed0f6d160e32b865b0b4914e61a48f3083f30ca40fc451f86aa2c0a06fc32d01bd11be21e8538889b0cc4900410d8082043220dc3790fc10fae82586eb0df21bdc82443a58092208a1d0c33907490e660248f8886c73bc4208821c82471594091402f862a0c2c10f4007810200bc003430187c214f428f42cd849e094c0429024856b18f48a342b386ae1974398424b8b7a016a10bc2b506020aca0bac03f239e221a097c5c1042e0672072cd5f03763572062ce451cb606fc6b0404d82c6059402640af8b7a470203cc0092249014e03480b6809f05c45f0404d830601040124033809600ae0ba803301ca014c119802700e600a60ba803300a6) (ReplayFast.packedGroup 6 0x1fc02f836d000e13cc1b4400780be001c01683c1076a0db44cf8377017e0da471281510e13059c763405f80be001c3fb805f000e1c242a484f712b51c2602f802d0af6158c741895e805b3464003837706f200b4384905e8e1b0d3c8b3402d86f2001c1e6802d0e1a40e2016c007079a0db4016899e8fef13ec4b2402d817e00b2386c70d000d0db600383791a320db41da83cd078e4212016c3791c56006401685f982ce3b3a02fc00706f20ddc02f85f909e61dfc1da835f06b91dfe1af83611fbd17e64f987f689e7267c00c802d00221dfc00385970b1e0de41bb85f923361de422a813709b613ca4f9c3cd076a0de41b08ffe8fef0de41bb87f707820d847f547f786c23fc21aec3611fc1017e003805f079a0de41da83c7210a0d741af903480bf0de41bb800706da017c1aec0110032267c00385970b1e0de41bb877f005a466c3bc84db026e15fc279405f80be0d747f583bb1fd90db61bc837706da417c1e9905a86db0f041dd906880bf0de41bb8e5b0776409a02acd4b13e5001e2cb858f0bf6374402a80110032165c2c7837906ee1fdc426800720e2071c7dc4007933e004400c83771e32346c05e80bf00aa163c2cb83790fee21346e8807f033e09e4093836d076e3f4c71a8e870302017c0e1904702960dac1488f2721723b6c23880069e3f3a8c0a28eda9e33004402a80190b1e165c1bb83790fee21346e8908d038e3f126e8c37906ee34646e88ffc80ab165c2c7837900aa3c642fd908c9e330de402a8f7703a63ff202ac37700aa34646e8d011076e3fba02ac5970b1e17ec4cf801100320ddc68d80bd017e01fc2cb8dd11f1e38d40dd81cf1fa6411c8eb81b502960bc41148d4300a938760ff8e369ba30edc0e98f6c9a37346c83383b72141346e1de83b320e1267e1bb8379133e26cc68cc58f0b2e17ea68acfef07723ff24d9cd1507860f641e7905e933f346c6e88f1f06f60df44cf8d191c3a1a5427d84ed09ee26cc4d485510e4e0c442b385349a33165c2c785fb1a3138761bc83771efa36861da83c11ba5267e78f8f1913820de439e8965133e36844d984ed1c3936861bc83771a36374478f837d1e9a159c4a384d509ae453432e86930372249c68c81a51b413c662cb858f0bf613ec68c4e83873625525c0c335170137467418f189a330de41bb8d189a370ddc1bc85970b1e374468d85f51be137462c7859706f237441da8f4289e713cc4d984e3135137462c7859706ee37441bc8dcd078217d46e94f1f9e3e3cc41da83c306ee0f046e9858f0b2e3d7c2fa4f7d9b9a3d8e1e68dde9e633cc47afcf1f08aa3a0a798cf1f06ee0de42cb858f1e6237347a1c3cd0bea377a798cf1f06ee0de42cb858f07b20f3c2fa905e9e3f0ddc1bc85970b1e3c647988f1f1a293cc61bc83771a3637c478c85970b1e3c7e22a85f49e330de41bb8f191ba237741d98de69e330de41bb8f19077e0f2c82e4f1986f20ddc83383b921052f462a58bd09d073a0c1bc83771e312cde1e88b369e333c646e683bb1b9d3c661e383b51bb53a0e1e78e829927153c64947898f1220b423a4b518aca43920e4cb5103913a0e1bc837707aa0f0c82d4e81a03212cc7804e77957205c45f14d3f8b12164c321406580ca00b262bc45d18ae433269acd3f1a691ea60e987a891b7236c73b8e8107a63c6c0b58e7a9d033c640b58e789cef0eec1de8ea291b7236c0b58e831d020f0473b48db9e423c5c1e08f1e8af315242bc47a98f3e075c7f1479fa082073c804477591b61ea202ac1271d0e02047518f2700aa02ac3ba879f02fa059c1ad8edb02a2411a60ec5ef0be63072752c54d1d491e9602287a48dd71bac058484b99f2212c77ac16f02ee2a72776c5c10d413a9619c872490e715244394e9d8402382a263c575098d3a3e2e18d949cbf03d487680fa91ff0cec86c88ff0cc50e0e03180390705001e0668006897f1b6c25f4e5ba06a0ed48144e4d87362fba70ec39b1bb932f665e8b9e9c2b36c41da8db29b43368c1da8da0963b2c7430e8c269b5f158c8664da79476024c4f64d9d8a9e126a647c015191d21ce439849a9b330ce43914d958a92140c8694d89867226da6aec3570e61354e2ed83a88ed318a43b44d3f9a7e0f441e28fea98c3157c630461f9552187a663c349198d18f60f9863c990f0c7401986110622088a166cc8705993546114904e9a9f074c0dd8fcc9a1f34346874d4b82e605e44444d499ba20f246f8429b8536126414c4d438ad2350a45ec17b117926960098009014113ce27484f31349169e07385a69a8f36d40df8fa69a87236c0bd88c096a32d447d781c51b812d460ed8b50839336c47d281c91fbd1fe63fc84d49a8337041db8dc29a7f3fc41dc8ffe9a7740b41dc9038809301241c84d399a2a34666e88d191be134d66dc8db1076e36ca699c589221934be2978525093d34b619e87289a570c4c185829a9a47034407a4d21837607446d24d1d83063472056c461015934261398d0899db0f4483341df83be33b268acd1520e20ee48464d1d830e087a68dcd151ba234661db8ddc9a2b0f141e8905c9a27171c20c45a788ca169a112c5bd22c2191a024c04904490a2e19d828a9a230cf45e687289a1f3d3c7d481bf1b6d077e0ef8d0f038e07746cf4d0f83be36a40e18dc884e309c468745d38b1a174a687c27315c9))) (q (q (ReplayFast.packedGroup 6 0x1c8ba48c7800e453a28bc0070a2d03f600380fc8b4b001c2d24025800e0092460d1250b260fa2459c71b08e230a2427c045109d22b601e839091473b9426b489f913e228c571861515d1228e30e86171711227e5c58aeb0c322e8a44bc5dd154905fe0bf8c4889371174281849a911f0d4464248898666024c90e47f7876e20ac3bac17114cd082e0c6820a813b001c04c809c8b673a4c6b781291af5168600385c100b50136003804d004d11160069194809f25440278ab6876f05cc0bd8a5c82ff05cc0bc89c6806b05fc2d980352405001e003844480bf0bbc3a3401188760e04836400780be001c2838011076d1676416880e876f15941db45978aca1cba003c0071111163e2d8850e888b001c3ba43b78e6a1cbc1aa8cca837b0d5439a402da41600b40e781d303763ec2016c3b7037a3172011c3510e61001e2228007004600b41a88938888b008c49340078046001c01643798c8e1a62011c0110801007e1de83d71b9900660018d211a8d0046011802d003200442278bd10a9618441bc4019888a006479c801e889307440dd81d31b51007e00f859d0b1e191c00885970b1e17ec3504445804600b422a801086ef0e041cd843b20b5007e909801986ee253c011802d002211540088023005a197409685491182256c3b9897112aa245c2c780190b42007c05480b706421b3421d86b51d090dde1bb8321119a10ec0b888c6883b3cdc7a381c51b190ede7d181c11fc90df61f88e3886ef0044011802d0cba11541bb837b86be0d847f143779112017c00c801f02ae02dc0644023800e0046011805f06ee10e43b9837b12ca2d442a4837d076e10e43b980110e72239a008c88908722f443b9858f0022168400f816f1166227c45186151e721ad4050888f01261b3471d43b791c205bc456437d887225945a885490ee60dec5e885650b420c841be8351129a1ccc4c08337076e271448589931356278449e43b788861ce44cb437d86fa110c224437d92d605c4470437b8b3a163c308863f0a960de60198b5086ef00b40118897088a0c82011c05f11f2008c1be89070b2e163c1bc83770aca10742fa832106f6152c2ba87f7210e41ac1db90a686f7004400f837b0afa1144050441d8a9a25fc188872686fb23e42ce858f0c82190c011890708a21dca011c351220a257c1be835111f2017c2ce858f0046004400f8e5f083a1904487854b0aea02843fb8e3302ce3b5a487c59d0aca25ca20ec59d0b2e3d84331437b8b3a163c320837b06ee439420e804b0fef1fdc4e2890f0c32265a1bec37d130e017c4a38551005624624c3c9870a92257e4af802c930f0df42ce89738b2e4394331831118190df602f859d0b2e163c2d0837706fa14843318973242627fc1b486cf02aa128a4b9c5650ace144402f495f8e821cec4e248f991f200b43a0895e91f3257c02f859d0b2e0de400c83771e72198c1ab81eb12e615d42288b510622009c01980bf017618441268727043e23e47b586811a6925ce3b989729303141c3b791ae92ff15345a84907920e00b24b9c7390e8625c24b2c5270259257e47081711e7225aa4a3c37b06ee0df4246848b1a3524e63a2873b12d644144e249278e8200b2483c74512bd225e0b988e08f530e6c21742ed86ae0bb2003cd4306a2001c22980190022007c1b48efb0142352c5a488970cba02dc060815700bd001e6a18351220a350c48387a90ad2144c003490786a2006400f8b49112e0da4882865d016e03240ab80068f53350c1a8859d0b2e163c00c85a1003e352c5a4889706d23bec87691050bf6197436786a1016e191c064815719251e7e3d4879e912f0d448a687310ace332a003c007112d22a62a784a2912f1cec4c3402d912e00b44b2489786b21dd23fec5410d76438a364c0f3094517de19f86350e45068619f8f9a833b350469d8dc880ab10fc904402d83420da402a8927033a1b242d0858f0b2e16743fe802d0bee097c2f78eae8d9316842c785970b3a1ff44938023003200440798151033e06d42fb825f181d06861b4819d004600440d080f302aa26020d0c1a100aa067449c802d0b2e163c00c8011033e06d436488971d663ab40dd8ea8912f163c2d086cf0da6154431a891883430da402a819d03411b261bb837d0d621adc35d89c11a3626a20d0c58f002206844838927127200b42cb8023003206d40c682571e6a3a840d280f305e2251a02ac34f06d20d9c1878339138201541a7859d0b2e163c2d082f10ee21ce432e87fc85db1974129419d929a0152016c02d0be625fa016c19d13e600b20cec9f31152067403b897e833b34644f988a905d637244bf8c690b2e163c1bc801900220ddc06d89390d922594176894723ae36a40d28927069e34d40dd8d97050e43640ce46c993e6035c4b986c9112d27ce4f987749a8335041e283d1204d1b261bb837d0d92346e2a884a293e7484c4c083691382165c2c78019002216840ab82f305e224e436791d7033e1adc4cf818d1e72241a4cfcf571e8a07146cd4981800e25fa44bc73d1381222644b88c102ee22224b9c9a901ba22a24afc74112d5225e0b8816f112d23e64b989810b3a163c4c3863f0c2a012c5a847f78fee264c30e890a8fef185430b88f889e7074c0dd8fd2876b3a047fe436d8ac6135a02fc007064100b600c801100fd001e00c8011133e) (ReplayFast.packedGroup 6 0x42a227c44f0af9188e1ab88ae876b188c1da896092770e9402281368ff312843fc4931a2d62eec397492b8d3e180c35041938326245a494c0a30191249e0049126924716dc2da8720922311fc29a478180761e02486c16311ce321a424c84908311e7e3cf80028b430d4c0f5824d035a0cfc2d088e702c6328a2d0c33f06a607ac643913b0b41046e2b3811a9213138424f431b868e0c6a444c54511111ff607187fc92070f0c6d0490187922cda08dc11b1955126e2a4849a91ef16dc8bf4859862a216230fc06d0c3d10262048926848716ec12148d3830231aa18dc25d11a5012667b804884e30c6c13848f186662d2a476c567228a1da44b248e38ace259439948dd86720d444b5914c91b709d4089917a917b0cfc45e48d7813e29c2331c5072165167e1ab831e89d3167c274873912d9167e2748966864710740dd81d11b3d0086191802112ce0d441918021220a259a010c7410646008490989608043167c2c8801d0a9a00ac2b2877323c220443318b8907d2130c010872516a21c82015c54d062200ac39343238e8605c446e42d185a209b419148bd8c6a3472455c185030e22aa2d7c33d0b5d22be2b28734804300842d1857b09162b92455c35713050a6619d829891231cf40b888e2911706ec0e98fda8be3240c12c89228a67154c65444e98e7a2b8a1dac7450e7a26f2003c351001e061c00b8189003a001c19c831f0066009c30891470141001e2c885a30be222441b4888b0a660cd400386cf122216642c88183076a22bc05f85fb0c22061435088ab09d2036c57444e9990a3aca1dac9c50e3605bc471400791220da429983351222222c2f8859f0b3216442d181570d9e13a44768137076a001a274c5910b461b3c3088599030622bc05f85fb0d4222f430b84e9127522f649f84e9831a24aa1dac533066a16442d183690d9e224444585f10b32060c08883b5017e114c22884e8876b16648e6859102ae184400786a10afe0ed42a78394876b16442d186cf05e2055c0a5891103060ed4274c8af138622f430b817311c50ed62cc91cd0b22003c2d1818301720e5424f845d0dce00041008901076a0c8446d84e911ad14ce1b488910be218442c8800f030e005c2d18189003a0c7c29885270a66009c05080bf082a23c448886cf126a055c1d6839491e3003c00b82f300fd222e1b488f105e6222a478c369112217c448685910b4623c436789f3122219940078183003a1cec481921b014223dc49489091c1e059c75449299c36059c7594911801e00840a880f2921306140dd8e13213e0fcc7e848f193562422457c8af040a080c7ab48af9c1e080470d48918be20d9c1b48335112223c445782f113e616642c885a303061c6c488893f0d761ba437e827d135a14142fd86e71f3d22be38d893f01b622ba478c00f004227cc47880f302aa24460c281830e3624fc37f818d1a1a3d3a478c18503061c6c49f818d1d423a7c0e28d6a91db26a435b89308be300cc87585f1066a24a44768185030e23c413182571276260c4884929912227cc0c281870d6e23c41318257138624a44c1c65d049d23c62cc8591030a060c45dc5fb181d22462c885a30d9e06140c1877b933e30a47d681bf1b7d17c62cc85910bf600cc875833506d222443bd890d0b22168c36786b7001e005c03f88f102ae17c42f990b3217215bc481477b926a055c2c885a30d9e06140c1818d1256260c2f890b3117a15bc3bd46419e7e071c7c745f18b3e164433285f10c8222ea495c185030624aa49ac00f002e01fa495cc5d1ead224619a893f0b3e16444488157125617cc45d86410cca42cc39d8934917706140c18f991fb206ec80d4891866a22440b788ba990b3b8c0e38eac98bb3e740e38f4498933d947f381ff1c3d270e49d86b7138522f649a86b713791f1e45e87c6985307440dd8dac97a304ec6b4414397a204f40a081431add2f465e88dc7027635d25e8c13f02723aea5e7cbcf17a204c409c8e9697a32f3c6ba81291b012f3e09e8141026a35a2331c59f0b321ccc331872e979b4494866466386ae198a5c4c59f003a15cc88d4b3b8ac22cea5a8c33f0c852cee1f087fa930724ac35b898295d324fc30b893a95c71d0c4e149f391da1adc48649c591221adc45749c18aca2c1a4d5c739121922ae4558617115d26a649f86bb135924c635a89308c471d1439d896c8c1f188c4d487350a4214ac393830f0c1d26a618583150e4e149430749978cae44f24c9c6e112b5261e21f905480b7094c02d824c930336846e6497f82120b5436c834921ad25d60788d9492e71c4c29f87e4886b0e6c21a476983e61da24b8c5b7220525ae4a3873292cb1b8436e85a48b4307ac887824d21d2168410e495f8aca0d44399495b8ace1cba4aac54d0af5253e19e8724926715942a68733128e1cd2480c901031a24ca4a3c5df0e4e180c07e493d80da449a408c54b08a215f214bc113022e027210ac041042a0a5c408493982161b9a493c605010e0fa2003c0071a151d5e00387569233001c6884917800e25d23fac0070fe9208e00388228cb7001c32d47e1800e1f82280c0070a01216600388588caf001c32b490f800e463a166c0070599016e003805a8497001c1254583800e160a485c0072221241e0038bce8c5f001c31748f9800e2f32473c00723b523860038b3a919b)) (q (ReplayFast.packedGroup 6 0xa2c3698d990c1d0a2e17f86550cbe24944ce89b90c16180c39682c7137e0dbc1b9833d0cae1c8c8a3852713220c7c21f828b120a0cbc049861907f2173490846f385fe159c8a6860f92c615f617f817111b111f636e86e105fe0b1c4df855108fa13a4390810b097f1954307447d85fe0b1c4df8567105e224c4b142c785fe15f42a3871305fe1f9c4d882c7114e11f446c42c785fe1f9c4d88351114a2514163855f11b10b1e17885470e260bfc25f80ff058e1b5c43c84ed12f90b1e8f282c6897f151c38984bf0de623e2452c2ff0db223642af8109097f151c389837506e20dcc25f47e785fe1f9c4ce48a186de0dd4071847a8fcf0bfc3f388a7113b05bc46c47e78a8e1c4c17f837506e623642b087e70fba0bfc2b383510e723d3439990ed1372251436b8937160e09b416a8cd11249225618a808e91271d0c4dc488d8cb2264a417c551105d19064b18f61124913760338d3309b915f639e896287b7069410b42ff85fe22341ed89990ac2234217fc88d07b60bfc07e89b50802192c320857d06ea0dc41b98973103210bc4cc488d911a224c2af857d0a820bfc1b7837506e203f44af86d7096a21e441a87130f5605bc4588475129a038c4a0489389ca15f2446c8c30afa190417f84e31125190621c86410a6e04b2320c3db0c8225ec21c857f09c20bfc07e895f130a1b5c389893f10f1190621c812d0a96153421c857f09c20bfc320888d0aba10ec4ca895f0e261b5c43c488d8a96262c2a682ff0afa26841a88f3906ce23f419a89e1125d19061ed898f0876266217fc8df12a6237c45f864112de1dcc21c857d07b625744a584e3111a02a448a83570c462d9c32586d705fd22361ed88df12ba22fc2af864112de1dcc21c857d1296138c1ba837106e610c429c881b128643e447081228c83237c45f857d07b6237c4ae894b09c6157c320457d91be15f4446889502de22fa446c57d11be46244ac457d911a15241ed837506e20dcc2b2840101fa257c32586d70afa15ec21c84e10a12227445288a10ac20bfc21789b51032151c67d48a5914a22c42af85470e2621e2450c5490aca15f42bd84e1113a03f41ed89a10e2626642a3847c913b0f6c46884391127257c36b84010c96232c17fc37506e20dcc2ae842f05fe12d243cc37506e221e2446c0fd12be1b5c48389af0e2625e41ed89a306ea0dc427688cf0abe21e21edc96507b6141c446889d01ba038c61a8892913b0f6c281889c911b0f6c281888d113b233c1ed85030a0e05bc450488d92ca22741ed8507118a22340b788e50d6a222479c88b6911b223445848c5913a158c2a6896912d9223635a88891e72223244ec563102223141ed85631022141c0b7889c92db14f44b283db09c20dbc1ba837307423a9430886b107ed113e2a58563089d25a621c857c92cb237c45f83db0a0e237c0b7889492af1ce484f43e387c600821edc8df12ae0f6c8f0873912dd0f6e4ab840101fa192c404857f08721ce41b88373134226bc4c284f707b6201440b88e50ac210ba4abd0b311be44244b448f986ea0dc447c44798d7611e24a3c565102124fe2ae897687b70dbc1b885ed08820f6a1c5c517002e0e2c24e493589161c82499c3a9224e1624004839292330e4c24d491387523d6c48948df8aca237c4d48918924f0d7c81349198e7a05c447248e18dae12d243cc8e110f1237e3a1817111bd244e32c85968b3b31bc2cb43f787ee1674239490f8bda0f6a486c9270721242e1ab862e8a3f09bc177851e920f151c2a089ae91f3238441a84b691df20a423948ed8a9a15f2473c81d10511f163e283f888fb0dd41b9855f09e21f9441a847c91c73904420405f86aa017a320c53f06de0dd41b987130d6a1456612884288fb0dd41b88103096d11e623c851508f913ce279864091c30dcc1ba87e491bb0b6416e82d513f9231e0369136917b153439448bb8a9a102c393872106160cf42e1917916cd102e2058cf6915707c404745a186ae17fa003c0070b412246003890c905f001c46e4823800e238a3e3c00711d91b360038996852f001c14b465b800e259232bc007128d18be0038932813b001c04e45f1800e24622d7c00710451696003865a8b47001c32b4599800e243a2c8c00713c5160e00385828a2f001c48544e9800e241a1dac0070c5d062600388f8830f001c4734185800e23820c1c007105d042e00388c681fb001c28b4025800e03f2010c0070b49005e0038024801f3d5c7d681c1203d001e0038021002d001e00b800f117a001c88487c6801f003c49f8185030600b40ab8934803b0cf4085400f8b3216440c181851176005c0c388bd001e007422a85af1a01061e00b88bd000e22ac2f887451a0d039628490b2802f267c00b402981ca07140e88e42802f26f44d685990b22061c00b85a30312060c27488ab076a0bec17e8f4d06aa4434448891304ae23bc3c680290ead0ed644884e9076a15942c881850b46060c4b684551ab61b344ab857f0d6a055c3bd49bd830a060c49f802c935b06140078017030624fc60783b509d201fc0c18185181e00b44b0c157221117c62f889608b5f11442a685910b4626a48848633136e14ac39085af082926ae0519170935315347c9499f9e72001a4b5caf312d63f640df8df492d707640e08daa92cf0cf4369493f8b3216442fd48af8676) (ReplayFast.packedGroup 6 0x1fac4b7802b8aca15348f0802b1136221439a873310ba177c134887f0dcd226e2b2854d23c21dcc19e8c150e4a1c9c28786c71a7e2ed42cb84c306dd221618587250e4e226c24586c5136121fe2618bd68fd708a44b7860986aa15942a691e10c5e00ac7c181231e9a177c2878269238e182449a46b3867a18ba0fcc9d910962d8c79c81f8860b0b6c0d283db108a05ac18241f99472212c35989eb06621c4c61a8a090d6e2df4226887f110a1f345c48a1106920b5413681f90fd52e264f1825713ed2df619887130d6e113443d88850faa2df4508834904da25fc3f58a4f03d2237c4fb4b7d8d6e2df40f489f713c70d3432e89e305652df630e8543012631ca5b1c84b242629523d4c55d07c210ec3d44b518bb21a62359c6b314a6484c8a449a3887e15844d14227844e1e8a5a5c3a3117125ce0c3822092b3159422a835502461cd42cc86df0dc619543508959004112e64b984b8966f168c0914ae395c60ea2587ccf71eea1a82579d06921420f3c6f44ae9a24a0a8c6714ae3927a2b8a43cc1eb06a621e24c0cd3913662602572ca1b01c627f2571c5e1234e0942368c2e30da1092e12585e70b2d2b0e4b7873d0e7228824b7ca570e86288a49bc937063225ba3edc745152908f63ed823c94e312fc4ca839f8b120e7a305c6df0b4613a44c5439f8cb21b321cec39d073e182a52fc7bb230512e641a84b8945f30d467c4a298e762b42082c10502062a224fdc4bf0cba2c1c3a985210c5a248c34c49f384ae319a4f1cc0d06d20c3c15d824e938b098453444a386fe128a4e1cb1d189526fe1ab88f303d60cec176915d016622440c380510fe915f62ef857c937b0c64187829c8417098c10543758aa2301c1ba49b9861e1c9a4dac619180526c63028642935f29a430e8ad6935b02cc05a801691bb0e048cf48bf8e8a2a7a441c3570ace220c39986dd0cc207ac19f88bf0de6432a45fc33f06ae07ac47988bf0a4e00cc643861101361e3439482cd032a1b042d248bf86ae07ac46e87b50f1a026c0ca88be934f1adc41b423d868e069411e49a384b607a41a583e10c9a28ba4d0c9dd139627844ea42458e762b0a062c0c50489267e67c899d9e9a26661a8899786ce089c1b449398e7629aa3a5c25723051836318874a89eb13d41f444fd934a030227dc6150c3227ba26ac6150c3229aa0cbc1870de6088c11081ef119a065c01041b98372135227ac60d063d0aa627e84fb09ea28a2062c2a9061100a601480c491cb1a0c49c472b91ca1caa357c4bf067a26540c485230e4618b4274865b0d5d265619e81890e4926460f681ef07d1263e12f8a9e93170cf43638722930b03745b8497d867a0624391497b87d642e24bcc5671e9a24c24b4c96900050d8e7788363043d1c167688ecf0e0a3ada4b6c65512d925de2ee869892e3233410e49699a9e25a24b7c5bd054125b61a888228b030cdc2c049699f4e070480445818b0208724b2c7270e4615445dc49638d762b2a4aec97101ea33f24acc5b5193d254e29091a8929707b4047494580c6019c86641b98372135a4a1c223125e18fa4a0c8a30ad913ce2798f4f1f520704808493f9942088a225c589089524ee8068939214e19cc85749398cda19f485449379cb20882497c2230b820872492c5052199245639d8aa0920f12fc32d80210cb2256a482c73b16f123f652f8cb691f30f641e68dce91cb1d143a0873b180523865d58ba707022e9246fc567160d23762b3862b0c761f8432d91448bab148c2ea4049871e170c02448d98cb6256a469c45d09aa01c48d148d186fe10622adc5530be110f62ad83e1087a10c2467c5a50f8d232e26c84d502323362462c5c70441230e01e804702b5167e0f5859e83973bc42dc81ca917f1f8416648b78c12229e04583e885c30b8446e88a6916309a439a42e191ba0ba417089fa914f283c1728b62914b46145bc86b516e115b6291856c91432334047489d87123672449c01b08ca3a423f3c1190fcd223e08c84d700ce056a43cc2751961211616d8cd0905f45ac5dd888e8fcf045400b47638e761d0456b47538b460aca0f0c1e118ee293a3a7c64d23051bce31d862b00411b4e32689868af314242bc43f987020fe2307c6d3055d182e305860e8dc3185430b8b0e8517035400b4035851600d22c3c28b0b0d036614580d88da70a2c469464185161d3a307c28b1089182e14587528b2309b4668457d8ec624e223ec1991d4e24ea1bac56708ba154439087270d8a0c2c188882317ae1cd21b2c33f056a0e3c67b85c30e450b1e2e1838e85170b1c909828b0e7605cc47243398b6e1a8217fc55102161c82163c28b0e8a22fc0b9828b85fe0b1c4df828b134e15f44b1833906a20d941ba88a705e60bc449b860b12890dd617f889c86e315443928721061a18e431485a30d9a45dc2d2428b85fe0b1c4df828b136226742ae857d12c60ce460a88d9126e0dc44a2876f02de229a1b8c37506e21b6408490fb12fd0dce23186ae85170a2c2b382ff0e660d44307436f8e6a3be418585910a6a1814393428b85fe1b944a286dd0dc20b1c4df836f06e611f44d385410de60a2c32d860b126e0cf45be81890cae24143918553065e184431689911372024c1ff88150f7248442be86408c171504195826d0d760b5407191bd11410a2e17f89a70a820b1c4df858b0c06))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c0b88093097e2a3c01a8197158e020e1ba89071046196c35f8b8e806b09640f4817101260c9425f8acd032e2b1c041830d061600d455f865907c20bfc08584e922ee1aac06c40838aa21b6413681e904b20c943938611041a1ebc3ea8844806b09640f481710126065c56385510db209b42a28325097e1cd43988abf0a520f8405380d90b96176401a83ff0fba211201ac1e904b20c943938611041a1ebc3dd80830476069c01a40d98aa2024c2a2802505fe184410687b70eba1fb40b480d70351029e1f08093032e2b1c2a886d911aa09b42a281e904b20c9405380a501b2172c2f285d9006a0ffc3ee87b706121fbc1a18881040e1c5438b81070472186c0c7839d1a790ffe2a2875d0fda05a406b869903531544308871f09460ffa01ac26d064a1c9439386b10c22083451587af0f661edc38a87170faa1f343f687ef05020ffc083803481b309b40f48259064a0bfc0858611041a28ac3d787b70e2e1f543ae834302d206a411c80d90b0e355a2cec7f7097e0e7c062823f1e9a05c45418acd04262b1a062c4bf05fe042c31680c509d110fe44686ae847f12fc538918b0dc6182a003c007185e1d0c5f0401d812e061c3f3807b02bd001e395802b086e00745f58007175e0cfc21f82db047e07ac874809101360b345ba87a704da1ca41838cb4859b0cfc0f5821f21d20d5c4798195059a198432f87e10a4e17c211fcbff168619340d2825f0b6208fc3e088130da6158454e443f97fe2fac21f8007175e184431d85ef0066167417a871d168607ac1ab88f30fc21be404d82cc8e3b19340d2825f0d1a219c3dd823f0b6302a454e459d8c2200cc5d782db17fe17bc31d833f0b62167c54e859d04d60d5c0f586d922e2028c8f3805b05961ab482945b185b62ffc2f78beb168619340d28d510e92477c7d9459d91062fe229cc6d905b6042463090f707b510ce1958754860f0cac5cd86bb1929001e2a2833f17fe001c54e8b4306962fac1f0843f0c9a158405489871032205c433843304be28941838f4d0e4e1f945fc855108b22fca219c61104be17bc346433597f2082e5cd91130ff900763958bff15f6186429c8357153a00745d7834904ee15141978beb07c210fc2b080551016205440b87d5103a1e3c19a816917f2035c2b38b4f0e66192c330865f0dae10cc32d816b06ea2fcc7778b75067a06244c585c105420a7c13590e0803b2ffc57d861917d609dc2a2832f00aa20543dc82630066082c1068b7503ce007219ac97f18c20cd229ccafb17fe2d0c54e89a317d513ee1b0835f1fcd113603d8016832f0b448798b9a800f0d5c0f5833f000e02d444888792276065c0d786610b410b4607182d0886f1d0c0b88ad28843039c076801685a31aec16843758a0a11741ba43f98cb60dca19acbf3182a2dd213bc09315f503162d18276805700ac4ce80c4844f3d3411341f98192113406540c583f200ac06280fd0cca42cc27084551e720fe451b89d1146628f42af895f1f421e8c38986d70a6e152419a8a351402192407b84590d6a1ff407188291db22074304842109690fe60fc80c5138207e401580c501fa0fe47d087a30a920cd429c43f981fa11542d884fb0a861c4c33290b309c210044af87a30c961b5c19a83f90abe167451f89e713ea28141f0861d069602a435b8cb710f61e4440b87e902da12bc21b459d8abe0ccc2a1871308b21ad42ce83e10c12210c420882910f643e43ad84730e3a483c1f791b08b3b27944f08a0289f729444f78fa10f46152419a8a4d141a084e3fe91131ddd0316062802b03f23ce41098a3b213e27b452187731f160f8452b8a4b1b4e1ad423bc837060310ec1904213842603f43d18809066a1ce4180444d934a021405b43f993d2291c4f08a06818b00ac79c80c4860328c45228a5713de2934506843f09f61e2a062c02b03f2031451d821381fa1ce451e40c58426255c09685490189084e07e840114ae29444f78a450c9613ec2a2809300aa202c40b87a91461031606287391495031639c89ed13c230d4505402b87f200ac0fc8aef042611547c58a1b14460ccc3898a1713823d344f889cd141e0d2c50a83810d6a2c3c50c83e1015210ec2b08e6d1fda41b42ce864b0efa10cc7db8821102608ac3cd87c3018a05b2109c3f903f200ac50e8aef139a157c51183330e26285c2a2845513823e8488489f10a46149c2a484e10696286c35a8459089a28641f080a9060218243cd882910f6331c0b684770ffa1c7450780ff01ae27f43088959024622bc13780d50d42026c109895c889b3e842a48a1b0d6a1c4c50b854513be286422683e10c1221ea1fcc02b03f22bbc39e83f88a7326844e3402b83f214e401546098aba2d9229cc5390fd6276a29cc7390e86285c5118545067e15344e6818523c21dcc4858a0f08721c9c4f883211432184405483e10c9a158429c8433143a2064281880d11ba286a1fcc17113b900ae01583f90e7200aa1fcc73d144100ae0158a1702e22742134c53d07c210ec1fc402b83f209a44b7860913b6271c4e486190ee600ac3118439067a192c4e9832113961514049878b00aa27544058809102e1ea44eb46098fd61d0c4ef89f10c321dcc015862308720cf43258a19064227f42a280930f16015450d880b1012205c3d48a1c8057242c304802a8fd705c451042698452) (ReplayFast.packedGroup 6 0x8221a1c1091902331a184c41922720e241f141cd8612366c7ce81cd1e890a161828284864b0c342094125801a0024092431b9b9604e475f4309861207040ec8dac86133f6c0df8df8860b0c1447c8af2860b0f1c1e983d51ba50ad66f48cff0782376a142cd491bcd09d60238392847737cc85a81cd1fa9083e6fa8141216906a6533818d1505066e005899a832f177c01041898a4e14b418d8ef881e7049c1ce4035801203ca003c0351e72001a085c9910a69001e77a800681b3116436d8c60809f01bc0af4007821603640278007006a18d419f85f7034214842a88b071e722a745d78beb17e62d0c05482d117f210fc08d8091175e2fcc16f819716e9046e11082230b8a0c546604007a426001a06cc0350056013c19f876f000e031425f823f0c6a2fcc5ba85f703423d348c5819b17f1013e01a82b5009e0d640038171006a17dc25f863504762a0c0c4865901b1042e15a8034809f00d415a817106b2001c55b81a9061100d608d8035067a26dc909804f02162ebc54e8035067a046c21f8c1517f22fcc16880a317d602a45a181a7856619740d385e704a1013e027884a8217046c11f8035a4261fdc909820f0236042c1428b75064a049c01a8b86841f484c085811b050a09d41828baf04da2a74192810b05be0ca408d8343031a083c2a889b90689083e17a811b064a042c5f08093175e0d2416f86111526334c10781e7068b020c17689ab17f10d0e192810b060a09d454e82df16862ebc08d833501062fe219ac26d154e2faa182c11b02160c94027828588a60a0e31984bf136e0bfc18586590e62176434b404f824e00d402742758216031408d425981662f4a106c27501d2450a085d2130215081e12b81e901260cbc10683050f5d065e13683068217081c08582df0236065c12c8bf316862ebc46f826d07fe2fe212cc1970216046c16f8171151e29cc563826d11be0ffc56641978652042c16f811b03d2065c5f98a9d175e1aec2a080e3069209b414183070f921f440488277057e207c5f0851b08f618cc22988d0832f12fc0b88a8f158e065c0488093009e18cc2298533136e2ee418581828217042c103cb7502e22a0a085c2070216046a10ac4f717a9042e4fd810b1685081e1928127023612fc1aa8f4d073e0d0c31984530a6626dc35881830122085414b83710c96081c19a8bf2840f0b9c12c834503d20ca40c682070f5e1ecc3dd87cd23060a1405180d70002142c0ad437198b61b320c1c91f0832060c3994343809e06a45f9827706690c96909884a818b12fc1cf80c4860b1eec3ea83048237046c21b921317fd06be36a87ff0181046e9098325023613a40938007086e2a740d78373175e2fe419e85530bde0b6c25186d918c2139440e88710e4a1ac43884325886e2d0c47d8437153a0c945d78afb1686046c2748127000e0d1c12d833d17d602a43a787bb10ce2f542f6844118c61a32192c437153a10dc08d84e9024e001c5a1834b15f6096c28f832506ea2fac07f80a914f61d3a08dc437153a046c5ba835717d60dc45d783430c96156c6618bf8868710dc57d8263086e2dd41b88baf04da2a741a4811b09d2049c00382df17d62bec197858717f20d0c5f98433060e1f243e7886905ea2f5460e85fd1a2e1104653868c8b0f2dd45d78a9d17d6156e2b081090db225fc3ee883b17aa14762768b1886e310dc08d84e916ea2bec197818d06e113c62db8f5686e323ac093800705c613c41b88bf289e3038c35d912d0ff9046e21b8b43153a0d2c57d81e904b62dd4197811b175e09b45f585610c9a02a45bd851d144a11045ea411b886e2d0c54e834b15f6096c27484f102362fcc07186bb17d602a43a787bd0f962aaa278c43716862a741a58afb04b62fe42af8beb0c9a02a48c187c1102610d45ea44e9886e3bd450f44a3982a2fca1a1c50508ba0d0c2b387c7119e1b74465439d89e207821b8c39d06e218a431c86bf0b4a1b3221ac441086906be2a982ef04de200c19e83570d8e06ba1ffc7fd237610ca192c33d06490e7631e837105fe1b1433086cc86e70e743148639119e196c3608372873b154c696863d0ab61b1c33087c686871b1444e41af8d820d0c2d291350ed206bc0c443758abe158461b43438aa6195c3b485a2864b0d542a982ef0e8e1c9c31486390b450c6e32b8732861308fc54142d198c2452c66341a9806a001c0d48171047706842a882790bee218c19f8635151e2b1c16881970fa2024440f822104461ff42e2831510462b320d4c279000e00d431a81a10bee15444318171158e3d348c58acd0337168c10585c51c8d063e189805b863209cc02d40358eea001c01a818f033605c45418093067a237c32e82b3034e2b3460a85d90bce0984563869f04a2139405d850b1c2d066e0cd87f6834f12fc1598b070a4200920cdc27905be0bd446f82b304c206343b0819b1e8d063e00389fb006b001c0158035021705c45394035806a1dd2041c4bf010500d62ce8765006a05c404985450eca2a3c0f48259064a12fc541833d182a10fc5638acd0db21164272810b0c96196455f81890e46184410680a714be1eba085cc15158e10fc56684e508b21b640f48259064a0364308820d0f5e0c6c0538abe81b30cf425f87270e4614840c48b510e5d029e2ae83e1041a1ebc3db881d0fda12d421383fc806b)) (q (ReplayFast.packedGroup 6 0x20c909811a82eb2ee48cd411b8106031413c88df1e72043408d845304f205d208dc08306a203142b387330f460c44557865512da237c13c8f39021a2d2441785690ade05d4348869309e6141426186490aaa17240058390818b0064041921302e628a2041c47b0e8a006404180c5035e10fc0bd40c58a5a0312041c08308a606bc25184bf136e14cc319830b0672208a041c01902f209e42b481af1e9a128c041895102e62a2454c826d05aa0c1c049811b0fed06be00c862c82f3267c0bc41a786521b020bcc1791439029619680a4833305cc3b140a584ae066200cc0a5003205cc9098762833306340f48713068e09b41698aa30e361ae2052c741086e006605280191ec2006405290d1014a00644f18c0d061e0d3c1ba82b30cba17643b84019814a3ce4052819902f200620ccc94d145d00660529213014a00645a48198803300640ccc73b0c75006600c845306e205d62b88173000624e40c68106803305cc00c81078e762a1a00cc0a5048a24e4086835115ba1e8c1b484a702ea06341908019073605540ab8106821b06640cd81ae820f04344d29127020d043639792051c0d006605283690ade15c400c84a708fa043427980bf034e1a541cd86e108250066109815701961b5400c421388fa084a0bac5710ade02941a88add0f4614ec1b484a70ad219240ba850b064204343ff814b034e1c8c1cd84af08262ac40708abc821b343c1d2810d1c7e1cbc2d241a7817e47dc0a88e2902ce3b320bac1750a16069a0bac17502a2032a11ac0a90685084e8038cf31f95069e3468ed30006059c0868e2e83432b940c1c0db1309041e6c88f4b038a3cea070c0e307021e2477740c58e8a2412053c3b50d3902960b98745094612fc05289b70c66114c648853306160a0c53c8bb91532196c0c140a58ade128c25f80a7014a069c159865d01461f6c1db86390dae024c1348a99018a1844237880b102e18f421e40c596a20bfa053c56b0ade128c2ac84a70ad206842fb86390fb6154435883e10a160c841b28a99070211646928514814b128c052823f018a1f6c1db8a99042629e2052c5710ad615bc2518749182a29e43ed83b70cae29b454b83470db209b416a855907c218f43a780a5046a08c421790f5055d02962ac826d0db20d1c1f0874f014a13ac08382d5014e08dc19040a7814a0f841a381e9012609b4195855910de333405387150e2e20d441e861b0f0e1f7c0704237868e07a4049826d0656146c22d82370fc628ac3c287d90c36184c070c16901c2183a3a7c4311032206c3a890f90a3612d23a4ca970ade1f6c1db865715321b640498269864211641cd8269187e3332251c17309451cbe8fb91270e5301b406042378736205c15f87a9046e10f2391cf011de606ec0e88efd0e06360231ec39b064118ee0b989dc8c6b09bc63a411b82e60cfc31a84bf034217dc4b282ff0a4218f408d8091060d11e6071838108f10d0e0d28342859b18dc1e0809f08a60b3489c80c701960f9482c434384da0b4c1a1419d833a0d6c69a454f95b20302166c63711ae0dc404f87b4831f0d5c02888f3059a26b4308863b031e00cc86c43738a9e0dca1a1c349068514762ae851c886b157421a424b8b2a092a274c34709d113e62a08b6a860b138418243f98b1a0fe21b8c03f06e10aa615484f880a3026c0284189862206221cfc593073d10ce2198b2e8c1f0d1c307471f82c6224a1b7c36f0e5d1c761cd890e8df302f456c46e382d63c0a370c6e119ae080c74e46e19f22387480946dd9c961ffc0b046db934a02da367c5bd0d9d1b060f482570d811b4e30e89b48d9b0ca40c692188d8f074c0e88de885030b8c14046c5a14e41a41fa8e308d8309b41698766841b044c10646bf84da0b548b8454f82ca153a357c18d1ef1069e176830f034d1a5e32e869c82f705ec0b98a788c5b05cc316468d9da609f4852454f8a9e14d41f283728ccf11841d6465f87c2269a275c34704da156416a84eb0db20e74158851b144d0ffe13682d507fd196e048820a8caf05ec544463d82f62a6231cc17b152d049609289a5223e0282316c17b153515561f485548c53177c2ad80b5013a463400b460b97fa04245d945f196461b8459245b1894216c48eb405b86ae23cc19d809f00b6321c2cf405b867607ac04f85df00a2088c497805b002d17be3b087788bbf07c405983e50132023a02dc0b500b5172e62a807e8b63179c26d45a59a7226044d989031ec5168e1df908c8b3b199c2ce866d0ce642d22ced0bd0cfa42da207c0c9081e0302028c1eb067601422c3c2571615156e06480c700f60272226c07d089914b661a87450a5a05cc54d41b99e7a06e2296c1730a59154e03690cc8a5b11ec21f84a289d307a412b89ce89471d1448a43c188a60f0223dc741086f05cc45f4433886e10cc21b874524262cb221bc437129a05cc0bd8a6c886f10dc0bc873b242627e221bc74502f227c2219c73b1661107e2ca8c9a88271cec58d43e3870209a40b384748783027c31b8d1311ad00fe229809f0c6e212446b4039807e00e4060439d84da0d1c3a8841e86131b8c36f83b506110e2e1a590fc86eb197415988df0d3e1a643b08c8908a6191a1b9c54f07150dc62298cba821f19746ae835706d21e8c187915d021e093a145c07d02a20a2a1a2c8f722fe16f434c420998e2) (ReplayFast.packedGroup 6 0x15fa11fc17700bd05260f58caf21d1017e00c8c01047e017c5fe8507144605bc550405f95422f647268bef00320524511810300be300c2af823f180227041cb8b47107a1e6c1c5414980be0ddc601409d931205a202fc01917b208fc600839d0bda14245fb8bef073611041f18be508a2017c5bc88a50c92038c76c90ab211233243d0405f80320dd4600839d17de0f8c5f2845117b211041cd823f0bda14245fb8665094e017c04e83ab0292053c8428ecb191611c42fa8ce12111027678b8d531e41017e00c839d17de017c41c875b17b20e6c220823f180217b427083e317ca11441ff83dd00ea0dd41bf854b0abe129c07f860b02d609bc17784350862056432683df01ce2d1c20b92070139017e00c8bd9073608fc600850917ee11642af84a709c209ac25a80ff0c161b5c02f43ff80322f641cd823f180214245fb84590abe129c2708805100e20743d5826b096a1ff407f860b0dae017c5bc4375803208fc600839d0a122fdc5ec8bef0a820e6c22c855f094e13841ba8805100e20743d5826b096a11cc07f860b0dae017c45243e3803208fc600850917ee11645ec84e1070214f41ba8807101a1eac1f1439d8032288c081855f047e2f646008bef07360e5c41c883d0eb61e6c1c58b4707fe1ea42b2881117c90e5e00c84e1180212f436b86d902462eca11fcbd9047e2ff42768aa1072e05bc511439780320e5c6018aa1047e2ff45f7855d17b20e6c600856523d62f941ce84250f52206c87c84bd01fe17f42f68ea3127a4232212c019180215941cb8c03047e2ff45ec8bef0736192c3268b47228a3d6c2f685fd21190e7600c8c010aca0e5c6018bef0dae0e74325864d228a2d1a1cec0190dae30042b2823f17fa0e7422c8d5b17ed0e7600c823f17fa2fbc600856523d62f945ec87a9103643e4550855d073612dc091860a872f00648848c00847f0064600856317b20e5c5fb857b073a13dc11f439d97b20e5c5fb84f7003230042bf85630af60e745ec43ff803230043258622872f00644048c0086eb110438e423f803230042a58549072e0dfc5f2839110ee3dd467b803d04422bfc11f809308aa38d46ac83d706e908fe00c8c010a962f9457f823f012638da1cec01918021154601854917ee152c5f283811fde1a1c340867520e241cc83a85b500090dde00c8c0108aa15947d0921b0af214dc5f28bf708b200645ec8c0113822d1c2af84a717de244c1f080a908760e6c69888e286eb419c43b8e2e86870d5c5b343418616209a19ac067221909ae2ae845909c60e6c25b40eb989208041018e02813f0064008809f15f62d0c54e800718021c4c5fc8b7501d62ebc16f834281d70064003872b073e00640088007013e0d0419a8be100322dd40038c010d6e027c57d832b17f203ac5f981f58ffa038c418875f155503ae00c845317d60d545ba800718021adc5a18afb03d22a741a58713041a156c32782ad05a6043407582570d72333c001842504d607d47aa40eb80322bec5a182d3021a03aa19ac01900222a741ba8b42813f00645a18a9d16ea2fe404f8baf05be0cd204fc019000e1cac00c837517c2114c04f83c086eb00645ba8bf9000e300435b8beb07c202a42af85470e262f541cd84ed087610c440c881b10421f943ac879b071612c415685f30e2108f608487910faa08f20cec19d06410c266aa912723ee33240ad401180320c2400880070e7a313a008c309002215941ba877323c226a422884e10a120ddc3a18c2b18863064777911308f10dde0b88a8086eb1cf40b88ad08613038418443438db204241ce43098032001c39e830881c31d0c008834306ea1cf40b88ad70ee6478422884e10a122ae45568ac90a8a03821bac56508aa44247d0921b135215e427085370e7a05c41908abb1596038622c80e086cb01b48c043438aca1cf41a189a902e22a121a1c171150d00463a1836506860dd400c873d18a2313c59284550aca15e401f8c390c9231145878c1b185a1aec008437580320d0c39e8375061305c456a409f86aa18dc04f8309123e1cca1bac73d06ca0d0c1ba817115ad0dd622a85650af20dd40b88a6a86eb0dd410583ff012205c44ac8a9086eb05c456543658e8600641a1873d17422e745d18aeb08aa159401f857917162e5c5878b851722244c1bb434386860dd400c800706ca10de00c833f000e242c19f854d0e4e1c943158bb9004a471c2cb4413830e032a1f5c17115910ede00c91e1000d0dd61a181710e8629a21b2c50923c10d0e00c8aef000d0ce619c8a7f0d6a2a1a19cc6b712c50c16182897b07d6414437d90c8860b1ac437683eb21761c1c82942ff8c322a52171c4cb12b5085600c821517e50a16142830505c62bcc1e5907085c70f5c67642d380322bec0c68b74835300640d442ad80320b9c1718b7485073cac0b58e8a84d3006453e424980321cf456a424580321cf454e423f98062bfc30c8be4847b331c12482ac846f00643284213963a185c30a8b0c82f300640bc41af8e722a7a0ccc6170c2a2bd20bdc74315ad05e60c68af082e700645f5411b8c961d2a083c5dd0591031611e808385a6164200cc08306a244140418369018a0064083852d02f2046a083c083018a25340b981068237006439d8b9c818b03141b48082818b03149098082818b066413c80c5023605e67a682f88237))) (q (q (ReplayFast.packedGroup 6 0x427c00f43b98d0e1a0484a9079077237d2414c34f132e1b961a7883d06ce0c3c4208369057609341278311057a43445a49105145a1b944e085651022191401588b7108a09ac84f85fd017a21243408679105121860988d789093427c2fe80bd0eea1a1c79481311be9211607b848d17951aee35b86bb189520f64f18b49107a001c422484192be001c4208845872e0da4178816f09d519ae80d866b203915362a6800690870c3c606484186d20bc4159883d907a1ce428a483d82de1ce44f1858e888b111403f45f5883e466a140c749050103ae0758c828b5705bc2fa45018a0216ac7a981dd1f3116ae0eb81cf203514067f3904d03a63d92026c26f06a616ac14e8c751192013436185008937246424d80471b2920e62ba84c8906b40a481a83b91b8920c63e592188aab03742aa482f8676088449b821c90533abc09c8db8904f20941de8df0904b0ad42d183d30776377a2d1c3d707aa168a15ac2b519fe0f641e190849047106c2cb464d900a05bc0bb8adb0c9a29b2410c1771531207e0b781771529204e2918860901b3c2c0948ebc85430a8413782fa83830704678480785f622bc17e44a99d56059c70843b3895212ac797401f87662edc480801e900b05dc0b78a9e838304f40a08d6d1aee07046b5480385a22f72273c4e7152d129e2538c428fef170c45e446b88a211aa070c3eb02e2038456747f58e7203921d9cbb70fea0f2c1d98dde8feb374c1df905e8fdf05c43f1c7430fc51fb620d8f8d0b2d14e621286370c36164429c86508fd702a47cb838a8fd302a40b9410b863a042a3c5c52523b11c8e00888a488bf15b422f466387e60fbc71244e797522cfc5f3853917d10f9e003872a811f07b404b808f07ce250a235c4e7213e03940b7802b09ce0c84331846b02e2151402f87230a0e20240248bf5070217f427b85f320e11dbe03d807d017e02f4450844c8e472fec0728bed0e260f84276918917ea0e0435a84590c13182447746638a9a305419e87cf0e4e1ac4308908102e22fb45fa8bfb09ee116421d446b8e46039423581710da511ae322816f0056139c391843901ca198c27d8bed00be151c199809307c21584389883707fa1fec35888150f1e05a406b846b053e2fd4778850910e5198e331872382e22bf2331c5fd0c8a0c84072817100be17cc3c583210be603945f683e10bfa0bbc21c8091017620dc88386b10d6a04944ba8bf489cf05bc0158007129a1c8c2b543ff91ce139a072c0e51dce00aa0fac1770055039673b80e5129a0062072c2790fd20ffc5f1866307fe2f8c2b28e5101ca2efc3b7833716262c1461986b703ea30aa072cc2b15720ffc4bf87dd107631840728c268fd300441ff85070ac61cf44aa8c3283df159418a81eb03de22c45b344a782e21f843f48ac901c3139422c84a701c2159439e8ad70a9a1f3c19e88110d621c9c5568ac11572184421d47e982ee276a3f1c73d15ad1f8600387228dc3001c39e86e08fbf001c37047db8a9a44fa3e8c5630a0e25523e7c54d129d1f1e078850a8f87427433e90968f7b1ef470a8db68f7b34541e783c31fd51ee665c87b91ffa0f647ff47b987860f1480847b78bfa411a3dacdf702723b823d7ccf711891eae71e84008f531ce402f47a7800e12da08ac11501d22c22027caa5009e475a109c213163d1e6e2a388fc8f17024c71c47898b663a4c5e844d589aa298430b8aba8f0b26bc55c47759d6204e46dd431b89ca18e209fc31b027e04ec6bc4769873617d40548432814f114c0534767896e1cf441547658b7216fc350419386760c7c3fa819301361d523b1c39702e215c23afc2db0ca11d76670919a8e1310940d286508d131c24712467791ca24ec33b868921851d660518a8a889311247a081c51b2d1d561868b028517052c1454751a142423434d90708e9f01ec0da453b92b60ea21fbc53d07ed10ee1f0853d070210ec1fb4019950a14ec0b7817114162ddc859874f0a1200645d1474f82e22ddc07e853a80332e5438c864902e22ddc29d86b50e32159479c8b830bfa2044322889f0be64312003c019000d00ae00c802a84ef006413b474b803230723a4c0191979040600c81008e8b006441242df80320b7a3a0c01918091cee00c8c128e4700644dd471d80322f1238bc01913b11c5600c89ea8e23006456f4707803229ca37dc01913ed1bb600c8b5e8dc3006462946d5803230c2360c01918451a4600c8c408d1b006459c465b80322da232bc0191779194600c8bae8c9f00645e4463b80322b1a31cc019149118de00c8bf28c670064590462d80322b3230dc01917f1184e00c8c4c8c1f0064627417d803205f2305c019156d17de00c8a8e8beb0064541459180322a722c7c01915a515c600c8c008adf00645f0456b80322ffa2b4c01915cd156e00c8b868ab30064504455580322e4a2a8c0191731150600c8b748a7700645cf453380322e82296c019149d146e00c8a108a2b006452944eb8032295225fc01915e112de00c8b28896b006453344b180322c5a257c0191621128e00c8b2688f7006461e4479803230ea237c0191785116e00c8b4c887f00645ac443d80322d7221ac01916a5109600c8b4287ff006461743e38032311a1efc019178d0f7600c8a40873b006455f439b80322e321cbc01915a90dde00c8c1e86eb188c395426b8b1e) (ReplayFast.packedGroup 6 0xdac10e43e7801a005403f43e38bda0c821efc18712e10e663b9800687032ee489243798afe001a14dc29b06410dde00d8015016d0d8e04d912f03350a161428320865b110c190432b86561a1c3428fe2865741043458fe482072a7c0818bfa8653129c5fa4327a1b61fdc1c9431f9de2171c2018c78855f199400382af0e550c1e183868710810c1e782866f1e050ad669a8320856316fc8b142af8e7230d433280070a663ce43d385fd1ded01ce03986ec85530aa4289864901ee1d140f88edc855b0bac17382db141d0a6e41a8b7f1b820efc813407780ee0c82074c0e906410a2e2d2832085030e04190427f897a146425d409d8f621e1c04e427989fe0c8213bc4e508b20f842ae84b884e343fc07b426f928e00aa12ac6270caa1a72129c73d0e86020a058c0b10e3643020fecbcf005507ee2d981330f1107ce295857a83e307c42ac80e30c7107c606d8554835b05bc54d41938b8e0a6a0c7c3931d1e0e420bdc6852035013632e817b05de0d4c12c804d035a10840c7826f06a6094c18781f318ea1d4a0bdc43908a620f40c9817a831f1cc415d82c1031d064e02681ad06a60acc32e91e705760b0412c818e809b0d4c026865d0bfd01361a98983107a114c21c804d05de05ee00380110ae205cc2b7882b0a82068c32f404d83e20c6441e80071842236c704844d002e0134156801103be0b4c71f841c809b0c6461081f303e20c3c1a98421191a31d402688c90d86160c0bd418f817a05640af85170a1505ee2f385d90bfe0de208ac0730e7a1092039c0730a8e3ce4388817b0d1a09b413c81150d6e0cb438986cd031a1f2447e87d50c22187422d845306e21c1c34e86a1069225fc35c843f03f613c44b6417b8e0e2d240b786fa8293032c06480971241023e226846501dd01ce39c80c480df18c40ca86cb19f9016e35d801880a309dc12a817b00a20d5c47989ad03d609340c7805b067626fc047819300de01cc62a910f02de00ac1908363029207542d282cb043d05261ab81eb031e016c19d89bf00a223cc4d6808f0326315406481fd0aca443c0a488750a1215d4235850704e21854019859e84ef016c4df87f504ab05ec0fe80d5031e05c402f423d931a42020bdc1fd01aa063c4df823d02f6017a11ec9bf03fa03540c787390fc62a7a0fec18f00b626fc062872b13fe00ac0b78739072d064e4488192834709dc2b7416d86560c9c2a041158d1a0b542194083800e1d8c003864f02da13ac4a685330106183c36c81150fba20ec1cb810903fa0dda08ac64f12fe0e5a041c00702da13ac4a680c503461ecc04186d706a20952041c5330c9e3ce425b818d05aa09b419480830fae1f2c366827f0d621d1406b850508ba04dc23e849f075a148436a888f0126141479c84b713e61bb41a78c0d061a0c3c08a8c7d0dfe26b40218e0a8107193c041810f0dd9068e003816d09d6193c4a685331e7212dc1b4818d072e0d2416a826d06521f343ec86cd04fe1ac43a280d70a0a117424f8521111e1ba404182af056208f437681a301fe094466c90cc847b0b54136808305621bb407f8c0d0166056c186828a842f023418f41fd8a3a11ea0b6c16f000e0e5a062c2b5000e03140b68aaf0e5505b60b6843d0a9e163c1cc83df003209b41f382cf0c262a9c23c416d818a153c2c78217169e0d5c28a8843049d03161f386e10ad61f7c2a780190d6e0cb41cc83df04da031411e858f08f215841a4866106ae159c10b8713059e3034868830f09461d24140824d0f361ae43e480a3016a07f43c8830702da0f8c07f85051799153e00385a307cd08f600383e70b46184c062821707ce0b3c1cc83df003200442b5823d0e1a1d642c7423d87320f7c00c87df0d6e0cb413682810f921f544bf858e83cf09b435c86cd03ce08f43e440c5887a192c00383e70a9e1b5c06280190b470bcc39540c584f20f9c1cc83df05ea031479c84a28a9f10f43ef83e7059e0e641ef858f0a9e159c23c861301521cf4545856b05e600622a7c73306a2153a10bc7df042e1cf42b542178732085c8b583e71066008a10bc1a30fbe001c1f382cf07320f7c1ab858f0692085c2b3872b05e64344399801909461b5c13686b70d9a29dc15742178c26168c0d187df000e0f9c167839907be1cac36c82f321a2085c00c83330e921f5c35b88308b470e641ef81090b1d153e370856a87330e641f3c36907cd14562b5801102de14521dcc2e500310e663f0856b05e20ad628a816f0b1d03be03d828a81d30ad441285a3104e377206ac6e5069e43441b48367061a0c3c41480d507320ee407480ef135a31f44d2854e877343441a7910506d20d9c186882901aa0e640aa91090c8a17f42688151061e1d34664886307710e661b4834f06ce0c3441480d5061e134486891050dca18a463f814f029602d4859910910c617f4322839907730ee4190439998fe02d4431910923120e642fe8c7f071e16243b583210c8a1ee4340896a8c530da41a78367061a20a406a830f21a24414372862908aa1be42fe864502b6141c2848ae306420ee41c7876116cd18a61b4834f06ce0c3441480d50afe141c284815715c6032c43b89c10bfa007e00f832081ab114440886290afe14a40a7815501a9218e89191249093036c0b78a5a908b04c409c8e94908319d479545cb807a172a1dccd350772)) (q (ReplayFast.packedGroup 6 0x2fc05e8cd91dca084444a873683cb03842d3844d03c6023c0a8807d031e055c88485fd0aca47840a58c5709ae14bc409876f017e02f432280ef040a29640b88ea3220e017c0cc84a3138503860ab808f0aca078c8fb80e10af222b406185650af244242fe875103ca05c424584a317e103860ab814b011e44242fe91e103c6054405f80bd04b2030c66e80e1153e094c5fd40e182e203844e28ce5105d09662fe83e319ba0f8c2fe826704c6097c12c8a5d00a229b212cc05f1d460964322805109162d0212cd1070332185419d90e91679094e2458ea284470cec111424382ae052c047823d8ac6090c772823c8487055c0a5808f0ada420210ac5631026228c22f41f38a4a07ca102c9ad1155079624584a31589078e0478157165503be7f88fff0c024042059cfef10ae3faa047c08f1e9a02cc04782ef000e01ec0ab80c301de19243a290b9048617f48f6845b03c6424c83b8f670d36013485240ef811e0bbc178820d089a027c1a982590cba0312059c08f05e20bbc24580110c35023e0ab8007011e3ce417987ff001e02cc3248745018603bc85c889703c503be251848b0d2102ce007808f05e63ce40a5815702a202cc09b81e523ee03bc2e791cd075a175c294914c834f1c7431985510c5a069c21f41e582a2055c09b807b00fa06c463d8aa5069e162412c83930cce1132077c7ff09e6030c3ff80ef03160eec4b480bd088e08140f284a8840b21b47068f991ea212ac101863283cb06a40dd848b220e3864102863283173ffc7e381bb1ef103be05f80b912d203bc00040b3801e023c1798f390ffe001c03d8157083e17d4552910d09e602cc05f80b912d200041d980ef87763ffc0dd8fc68167023c79c82f30ffe001c20f8aa50bea055c279800f225201ec886807d0296054405985c3090a0e4c0f286a901de177c0c541e58e960ecc229896883170dac38e843f034a12a2059c0c306d61a2431985510c021aba007c08f05e63ce43ff800700f6052c0ab81510b62062c00780b3083e07948928c5683cb107c8be811109b5003e3248745001e222c62e418b8ffe001c2fa82150e8a116c0f2818a842b04dc22e83ad0b9d07962fe87ff000e19243a281e3078e18040f28693155d07960db908883c73e547eb81bb202d062e7b98ff703763efa059c45d093e14844a040ad9f763fc40dd8f6e811f094c03d808f112201f40a5815702a20bd419d80c3094e02b4143859f0316030c0b9865100f6052c0ab8151059e01d4212870903c61eb43c885910152331c30d85a7030e12a40db8ce709b502b619d800707be02b466d82150eba13ca047c25305ea079403d807d0296055c32885910186129c25680a3016626b448b808f015a186c1688636895b031432e8250894f219444b85b109420dac30d41e5859e01d42538651105610943848257018607943d687bb086e13a21e7c665079d129e003873d0ec50f3e39e808286430f3c19043d187a20c821e6c3cd064111062208320894713dc19043cb87960c821e4c3c90641124e2778320891713b419043d989c60c821e2c3c506410f0e1e18320877f0efc19043bd877a0c821ddc3bb06410f5e1ec832087a70f5c19043b387a60c8206cc55f01b10dae1d9836a88bf141c22f447d8ac21faa23dc8770f5d0fe62cd83f888f315344ca44659352001a22dc5b922c511263e7800683130c5c0c443478d66001a198c54d1a59081e1a38206803b026c00e420986620822222c0450c8500d600a803488870f9c64e443d86421ef47ba87b8878f0f1c190443b822a10ca130c26104ba1c4221bc7e90b21107639389670e4110360348ae087670ecc79384b321750f561ea8320855f114c22880c5855e03121b5cf1b211a12b484d433f89ea14d2193c4d50f0904ee33b893b0cd624ec338867b2045042e00f8aa90d3d011619085f3000e0e6402280bf076e042c0ab815323ea17f46628399000e0edc19f91f5008a042c2fe84511e720c9c284814d02a602f405f8185027637fc0b38e98827733540b58e7106be0b6c470410b867e15341db8725008a042c2498c8f0fe1042e19f854d000e47d41cc8451008a02fc1db85730e4a1c9c31585fd0056321c20684810916140c08583e906d6006c0f7841d0276203220ec399000e11448fa802b1e720c842f68804881b0cfc2a6800723ea0e642288045076e15cc39287270bfa18442708f390a1e1074061802b0276103220ec007073211442a6833f076e1c9c31585730e3e01140c2811c881b00ac3588321101a0dac0858457083a207a09dc13b02663a62204c0e504be2cf21b1c06308890c9e01e832683df018c08f4045800e01148f0414382c2050c0154045808a07bc003839908a2153419f85730e4e1c94308862b0066022c29a848b22aa3e1c23380d102b207ec015404583de001c1cc84510a9a0cfc2b183630a0e140c393802b0c2218ac019871f011620e40fd804501e90d8e3ed800683df153419f81ef0e49092e06880d303f907be003856503dd01160228363007107f60ad81fc83df07bc4aa800683df001c1cc84510a9a0cfc2b987270c2218ac019808b03de14d2045c40907d2022c06041ef800e47d41cc81ef0a9a0cfc3938611006611442068f390642120435384370de60a4c12588070a0e1fb42fe8d350be6112220ecadb02de10ec410436b817e) (ReplayFast.packedGroup 6 0x2fec54f8bed17622d1411a801887ab0f546f98dd5079a37d21eac3d520e60f5c83c43d587a20c8485a42ff94ba0bfc54f4217842e14d21dac3cb07aa41ca1cfcc8b053e33842fd438b840a41e21b5c36b20c60efc6eb436b87960daa1c4c171064d06860d080f7114a3b021a5c58b07120fa2162c441065a2f6a0ccc05f03320b1457e42cd859a04e40948d84859b218474d42c58c2e1b4c07241e383c61cca06ec0db01ba2e5a161c16f01f9092643b88ad0195090631b82810add08f6130842504ae20aa08dc43b0dd90276003809d014f05c4124409d909602740628f4d073e027c026865d05661a7436f8599076a035a04ec0c5013a1974028839f05661b7c05380d6813b212c2c8851f0c36157c21280c502e602a404e882b0236068e3cb875b059a15bc1f0845e8237212c28f82ef06aa0e2c07f8747058616a408d409d82e603141cf84251096147c1778591013a0e2c07f82c30e9e046e0ac87c702bd027642584250b2205cc05480c50f2e1efc08d82570f2e1efc3c981e903ee0e7c2c8834b05de001c2b8854706661c4c1aa809d058a090435886df0c96029c121411b83ee16442128173015203141a580910346114c08d823c88bf0c04218c63d086110fe31e849304fd10a6820902910b640d21cec257000108161e68601212905a60b8839c81af16442b7800700be20ac30e81a306661c4c2a282b3160e237c0b986d70a5214842ab861b07c20f7421c8837040a2cec31e86b11016205422c8817103a1e3c31b843102d205ac06b890904fd0f76159865d0d3a1a7c2da8778869f216c80041f18c9207c407b8edc85830b04182434584de03141a286fb06a20d3c2688558869f094428d83dd0a5a09b416a8aa70e2d0d161a782510a3610fc1ee852d0566197438b812102021344275802b0ab20d1435b86bf1e6610a42298f2484a33ce429680c51c9e1c542ac802b06e2063412882570dca1bea21fc02b1b120312219c4c30ec103be12b8432816703bc059885b079a3ff221ac30b23d1098e1318433831a0002143c2870add10262048e6f1cf2216c7434409881239ac1e68e7a8813180442b8e70880b1014711885b1c51101642b83cd1c410ff673f8e8d10b639d21d9cce106090eb677d8337062a24fa1b9cdd90d36379213dd06f211623d46f74087810e09ea1b5cde30d3637b219ccb370caa06f20c2c1850c92440c19d8634836b18840da432f865e2f9a039c07308650cbe1408bda84f710141f4400180023d3c13d8d8b07ae0f0c1908f5106723d2a13dc0011e9e09ec7a58857077618047a880031e92173c22980c500023d3c13d8f4b10ae3d443008f490b9e0eec22880028593158c63c427b822200047a785db0bca3d4437b8f5884a300042458f4e836b125c164400184a2000460780011ea209446c583c5036909460008f5104a23d248c986fd1ead09460008f5110b63d2c3108f5900021bc47a841b5a34e3d2a000c32f1e960dac6c581b504a2000c34d8f4908b600f428485030002018403f4251836a08e622a85fc836b17f41b58d8b04f6173c7a48251047206d47a3869506d23d4c1af856f07ea02fc700427b8472114c2fe41b58bfa06d4229802a84730dac6c5832f1e96000c34d8f4904f617f40da823884f70dac6c5832f1e96000c34d8f4923263d5c2528ea108b609447a3829f04f6156428285510c7a0e6a128c36b1b160cbc7a582511e921a6c00185fd0d261a5422980bf017a3d547a98e011c8a0fd421686c084a3049c288851309120dcc001823986d6362c8f18f35007a0cbc7a591cd00fe175c0308f5504a23914435823908690dce2528ea106d6362c2e78ccf080613240948ee886d70dac001832f1e9623d47a488531c0212940b38ea086d70cbc1df8f4a86a700241ca432f836e0cbc0018d8b07960ce68ea8f48865f17f42ed8693083614ea173d1f7127a0322143c25f0e7a0a1c02286d4850f1cf43a180e523ea05c455d425f895e1d0c072873d15de2c5212cc8d32249094e30e854304a6173410241e59abe023c72e40fd81262b2407e8743153103f60498ac90c7603f439c8aca82931c0c0a440938c7611542b281e514c6096454c881111da0d4455984d115962af404983e1067211da0f2c63b1e722a648fa81e484b318ec22a877303c9094e19791fe848720ac2b781a319bd08f61cf81bd227a247c36f83b4842b20ac3288591084a03c40b980a909d21f043cc8cc70716186c07f85670a0a169c22e8373128a056a108c2e70ebd083639e8538840b024c30e83fc832f1a940cb414b8a0e0042070c1570296023c11e808f01c206d410282f1235e100406a885c840b023c4af80e083cb1cf456541e38afa1cd20dac961011d05461de885b20d904de7c78f790c023dba070c1e5017e023c0ab910901c2090c008807b00fa078c0a882f50bfa04dc1c890db07263bc410685890b8608842268d2f040a06d4279848b16e62fec44c8af8826f055c04791090486030c0f285fd01c20bd48fb80bd017e4784008807d03c6052c0a880ef04221524106849d026e11342978e55040a252c52c8ea3220e102424586d30be10846391864920fa42e4300909883cb055c04791090aca478412180e103c615e439188ad0c9217f406190ab20fa0f1c85c40e180f6023c0a5815701c2169c22682150422030c0f242118aca)))) (q (q (q (ReplayFast.packedGroup 6 0x18c43138753125901de05585e901b206ac03b40d9815607ac11080bb05d902ae22a845300ee3ce404e91a7036206cc004858907260364055816902e5036621281710e0d02ae42587031bfa0a2c5dd80ab02e209742fb800f0a0a030c31686d9204102ae381891b1bfa164405480c3048d01de79c845500ee02f406c800702da03cc047809d05be046c0998fa30e12069405541338266397412e843682db115403b80bf01e6023c306800f013a03c410880c3198a1a5434985fb06822c02079c455109501de79c845501b203cc229802b00ee03343a081770e120bec6cf41158b5600aa079c0d908aa001c79c80f3020309a421240f388aa3ce408081730b2202a404e865101e6186c087c63d02121b64663848b229609fa079c4551e72003c06c8101021e0cec0b985910152114c2b3850521aa339401480bb01e60872087c09d0ca21c240b9859101520b7c17a81df16160c8c72e819b0605040622a8f39013a11541e740f386ee066c0f688cd00a6154a06cc65d0b4101261ad835c801f043c0078c351095003e080800f01ae142c229810f022a012417782f3011e091406c816d087a098432e818106ae03cc1454181874a0e3c3a685890b8633d4677877082db040408782f305de003c57181808203003c024810f1702027412280d708a605c406c40f38bde1cc206cc6370c3605cc328856f0db2042413b40d782da03640c080d70d2d036606c810e81af043c06b80d99c9e027206bc10f01e62534007850b0422035c024800f048a1c4c2a3873d0c6e186c0b9865109ca0b4406c8423207d03ce06b800f0202048428680f31e12252439d40d781ae05b661a810e81af0454024800f02da0274122884b011e1cf431b861b0ca20b4406b80a3081d0606024800f041905b6024800f013a08320a4c35f1fc1043e0248719001e043c3a2850d01e607c2087c1150092003c008810f06d20ccc389809d013e164431b861b0a8220ac16982df0ca20d5c35e834903cd043e047811500921c643a2864902920d445a4810f021a2b743bd4149813a0bd2099c25d0e1103ce079831b03c1045606681f700921c4c0078f390a8e0f04143824502e2194431b861b02e60f8406c40cd9e720272024c00f009201d2053cfef12663ff203ac007072e19940418571169205bc12840498cca020c1ac809c801f19940078f4d0105003e08a800f019a027438c884b0b4e029c35a813300a20f040b9856f04221c2403a814902da0324209806d00920c04259416d81c222b41208fae80eb1c2410884250b2205cc054884b07820124061824102da01d438180bd03c905b60b68f3d123637f4123416d9f761d747df4133814e033441588df084a0274328884b0ace04cc07089310b0d04ce05380cd1056237c21281150d6a0274328800f0e32159c498870904ae2c2c7d682930eba303a053c719014d0456066873d0c6d033661a800f8e3203341548567160e3d341a886490e8a3ce41b48c99001e04343bd40cd9e9a0bd416f87190c921d14389856702da08dc39e85910c6e19441a4826d11e22c1c3e48fe9022a0afc116822f045639a482b877d1f6902ae0b885f680cb085c19f4063893e12a202ccdb11b66216c6dc40578ba2015c6c9820500b2124c6c980ab00ca05340318eeb038e06ec7cc40ab869e406a032cfd910b63f2202cc0571b2608140a685e30f0221f428040579b2602f402b85e3015601647448f2900ca049c070874f154a13ec11482a502f9019605f8e390f02083c228816702663b7c032904c80b3216c02c40ab817a02fc7f98e731c4e3c4c0b580ab0f023dc4110816703fe3b244e38065026640ba055cff3024e03843a78aa5015640ba02cce7d20023c7402c812701c21d3c552903b015708a4152835b02f90166800878103a63dea02bc0bf017a124c1028057015613440a9901b1fb2070c0dd904d1f320a44221405780ae216c02c8e8880af39f402b8fc88157124c268901b1c723a247ec8f291dbe00c40408231030203343209199220e02aa268c85b2002071c7e444939fe63ef40e3907886fb41e41be90a6833f04442c491f700ce00ec605819f00fe169c28381f30edd083e26880c51bea114c01584930272083c1d58edf212a215447a907889a33e6480d80bf1c7208840ff817e87170e2c26890950d36429a268c3c910b6421a1c5d07920c20ef4835420589a208141c5885720c1134683990b510b6423a259c4b31b4912be2578fec897b3fcc8008601202512ee38d805e8973358473088f51cc512de8018ff50c024052228c451005512a6254906a89673edc47a8fc2895f36d447a8ffa895b13f489240f981f2001a254d08711ea37aa253cf23026237aa252c597068622d212fc25f15e912864a98810893f127c34d83bf1ba9127e83083cb1bc102b6056869b03150d9634f8365003d06b60bb81ac893b09d424385890696004c89242ff82ee05bc17f42a185420bf2249c1311e5112263d48a9e88ef0a2c86d843a831b063457c848b19e1063623b8cf1018606347bc83c31b2d091e2448e7082fb05ac123879d02f912266b288f51cf512167888f1b11ea360a23bc0190c322db21b5c36b211237b447a906c88bf429c1e58df488830f241e88dea887710ec2208857078a37ca220cde107ae423a1b6c56309421fe41b6443b9bea42d41e19094846b) (ReplayFast.packedGroup 6 0x1ce14080e48003000406680e103760da41af80db0c7a128c5f882db1e9a2eaa000c07b00fa033407580bf004e03bc0f5800100e6003c04f844703ba070c09b8fc70b822132039c0cd03d603ac0778001017e02f4007819f081208140dd8073026e038436e8c0b0b12162c2e2897d03ba417c7159099040611b4109407386b60384022883f00be01cc0b581dd1e3605140ebc5f91c5504de0e781dd026d067e0dd88ac800302cc7ff8ef103ae0002003c19f000d09061b68006847b12940034239a202001a0a5c14b000d06160c28006846f0ce400342318592001a117c44f000d08b63e9800680bb0174003422ba356001a0f9c1f3000d088659b8006843b251c003418f831e001a10bc49b000d035606a8006842b208c00342118fda001a107c46b000d0836906800684131f4400342078f16001a0ffd081000d07e63d5800683e315e400341ed84d6001a0f5d1eb000d07a61a1800683cf23b400341e58b2e001a0f0c8bb000d071e31180068377356c00341b992be001a0d9c62f000d06c6408800683573a9400341a9898e001a091c123000d069e1d08006825b04b400341a5a436001a0d1d09f000d06067c5800682ff100400341798ac6001a0bbc573000d05ce281800682db1424003415d8a0e001a0adc549000d05262b28006823715ec003410f8aee001a084c575000d03ce2a5800681df08e400340eb8afe001a06dc4a317cd035e16280e506022fb2066c00723d6038406680d70af240d412483c7204d035e0038fe108aa035c81385cf1de240e40e98f5c81af0f342fe9038819b001c8f580e10776215c30080cd08aa02f405f80d70bfa40b206bc00710ae22b422385cf1de203ac7338221198a05146d78f0b02d612ac53240cd800e03842bc8249205103160ae80e102b502c60a4885b0efd02a62f58059078a0f447f540a5814a3fbc1e88db6814b0f5c1e68db0813f34fc022844a81171814045409d855a0bec195408f8942001a041c26f000d01d6404800680e72a5430a8a9e80df3c3c78b885b1e4101462f0803fa24a008e0338728800f031401f80230cba001c028811b00e605b4007807500de15043b48f3905b60694047856904ae23a2037c07500461974039916b007e0144007808300de0da4047c09d05f1020e332807301061adc0b680230cba01cc79c870902e6001c028811b0b2202a417a807522d6003c06b82d50d7e186c7da8e5d0ace117405286a503360ddc3998107061610341ef4075807e008c32e800700a2046c3328073010605b4328865b0cae1adc79c8543097e05e40f4861d04ae082201fc0230cba001c028811b00e601d432d803f097e0dc4077407580a2008c32c865d001e035c332807301061c4c003916b007e01bc1a8899706d2023c06480cb010a014c05b806d02ee069c0b4868f0bea17ec2dc87610baa22a40aa86d9091602c2037c00702360bd40664051986a212c028816d1056008c32e842503d2003c06b866500e6020c2a3806f0c36159c282845d037208f4384821504861bfc7d4406f82da1644011865d084a05cc0548073021e1942028c0230cb2195432e800f01ae01cc0b6833b1e721644328842502e602a4028802104e61b0c68483f90dae186c0848cc70f2a1f6403780f1053a0b3c1ed406f8b2210940b980a9198e1e543ec81090e760f6a028cf39001e035c03780f11095008e007869d0d3e16d4308807302da008c2c8865100a2237c4ad88d9084a1b5c12a86251056081c2b7405182da008c30d807301b619442c8809f00ea01448f3854101461afa03ac61b00ea109204fc0f3001e1a7434f85b501b6008c0038647013e1de4159409f801e035c039816d042a027a079c16d00e6008c328861b0db2003c34e85910c220954312882b0ade0f74103842481b7008c42540cd847a2c2a011c00f0d3e008c2ec88b90d39027604781f880eb16440b980a90ac2068c6634073813a03340b680070dca393c7a680731692094403a817f02de16ac06d80f306e206a41ce41778ace24920b6c3590cca1cf404e808280d701ac4274169801e1a8406480cb08220d92099c5db15d104563b2891c821b46d403bc03d00ed041e87383030d41040683b909310b642e206cc5fb0ef2041a055c4051c69029664b86cf0d4101de02180ca809b157c05483e1086100a622c83d90c11003e22a8007001e013408084550156003c00380770ece114c21c81e90e7a05cc2b783e10229003e0558455000e114c03b8439001e01341a880d9129a2d241b4807315ba0b3c04780a5096212fc2b4826d0d6e12d408680a9154e1dec0148633083e17d41518cc312da14142e1828a814b05a4099855b014a195a099c3e1026505a623780a5073504ce0f4811584ae094a06cc0d9133103ce079860a81b3114c0158455015601dc72780d9022a036c0b780f3896a1adc44440ab88aa001c229866501060e5c0798571169202aa079c455000e05c41cb40d988aa114c5a4860b015705bc015404d86ae197402680ab049e25dc06c40ab88aa0c3c3d1809d0cba0d5c0558b010cba013434c40ab809a19741ab8699198647e4398404d8cba0d5c22a8077000e114c1d185d319861cc406c8859015601343b040d986ae197422a80d881571154003845300ee0e8c32e835701560c3c06cc7710dca0272055c4550f46212a03bc0ab00ee)) (q (ReplayFast.packedGroup 6 0xb34241850e80b302fc01a8059001e1a04092c1a31009016602c80a902623c0a06fc2110235008e011802e81a3029c08d800f01a21aac0f281e910b903460ae816d006a02fc05d82af001e3e1c2338015224e034406f80db8272036c1b084b901521b8a06dc13d02d6121405481250d0e036a09ec2470972049434380731cd504e63f18488824b02a442d83c506c21a1c6b18d7d02d62a7a06fc00d0036011405040d182ba003c06a8b4903f1014e157800f013e03bc02980d5238e05fa029c053008a0abc08d8611014e115c0488439024a03440dd808315b608fc40f81ad07c21c4c2a1855d0ff5034600782af013e0ea40228e530432086c30884571f0e119c06880af017e00d402280bb0122003c66d80df00221c8c02f83fd035e05ac2428f1507a2361a06fc045055e003c21c808315b608fc161881f100a06b439f87130a7e037c59d8a78824b014c04d821904360114157811b001e029c29880bf02ba01d426480831a4602bc15081fa80ab12043c14053817e00d400782af013e2694892811b014e14c40298075037612342308083023e0544402884500b21a1c6ef4053814e1844157811b001e191404f89a5224a02fc01a853108ae024421c805503fe014c09c832f024a01ca09cc19d02960bbc22484792252180c0f241258c2204941408bdf0c7a082c1f18b6d1ffe19d423c8603212d049607e8bdd17e2151431e83e31a6e2cea029c0bf006a0abc007812502ca04f4029826717ce003c029854502710596072825f04ca2f7c5ed863d07c6417a09ec4e10122003c21c83fb0a7a203c41684730d621124008813d027205065fd820b003104f65f487fd16dd04e605f80350176024421c83e107c634a4123905f08561f12092c0a91fe10156270803501220abc00784390106143c56d82c3103e2014264853d050201541f0880f07ee20b43588475089221240c1812904ca3bfa053c5350066184429a803306220c5c157800f06ce1c9c053809b03b9029e29a8311063a058c0b280bf055e003c00b80a1043e049409c81bb0bfa05040534139824a14d4188831d02ca0abc050821f0e4e02fc00785fd027a04e40a0c7a5055504f618b91030e6504e600785fd06220c5c1b38033006a04e409e8d051a4e32cc340847106c22fd209ec6fd0273003c2fe8138824b14d4188831d02ca0abc050821f02c6005c393831706ce00d42dd81950b8a049444380a703fe1c8c09cc0c31a99029e29a8311062e0d9c05f800f0106456c0538804824b06ec3644035855e211c43b8ef1008610442c5815b010e00d40bb847f0a6a0c4418e81910d45029e34386790ee900d642982af10ee04940c68083108e162c0438589008602fc0538477006a19f409ac1a3019f003c4024035817e0abc429812510ee211c2c58087031a020c09c8ddf1be231a409e81351aee360c24380cf02f2048408f81511c9e00d209cc1411a8a04e476d8149090d049609288768323087c4d240a782b6029c6828db920220f0c0c88ffe814f056c1bf80a71b6e317c42b8db303234494499807102f2133c8d140a782b60f5c1e28d03014e3ff40bc84cf04b10636157816d008d0586075818102da07b20a8c1ad0c7a2b6a0a3c16f064d03b6076814707921a6c84c4147a0c60ef483e41439fda3fc41de8fea82330b9c00f40e781ce3b5207dc3bd1e2103c67fd885b1fd903b68558151211103a684590ad10b641ba052c0a51fe240441908db881cf3b2c42d8ec4819b47b446380c8818b1f0c339866d212900060bc815d000100e60ae80cd02ba0a4414a82ef01c207fc291824119e21bfc0e6402f82ba3d340178075008e0ec4038838103720bd4182402f805e011c09b80c502be03c489285e501d200e417a80d5033500be08c80c501e23322011c13707aa051c07d800f008e07541798289051e03b40738295066217240ee878d07be0c741fc83a700462694017875681e304dc02380c502be03c403a91270e5e269479c82f4824b01d449940fb808e04dc06480cb050a01b40428517049103a618480fb02f2092c26c405387d62fd2027c43b0b3a19f43369097078637da023c1370516013c02280471ec22c140d38209024a395c0624047809e04dc145804501d2003c0a184770876002c4618043008e027c20585bf032203040b0887d0c86181c60a82f5056e093c0294143826e0a2c02780450c22050c0628161031a30441638330831b0a2c77880e9001e0bd47a682b9002206320a1c49901f1013e09b828b033e050c0af8275093216240e582c1009d067e09b828b033e11ec0a481ba833f04dc1458ef101d2003c322843b033e07761c48198833f003c17881a301aa1a04607897903f104966048125018105160b88a58826f052400040db80e63c32055c4b70cd212f2003c68104090006070807b000202ac3d091a7000e00b2055c0010156043c2a681f101c22ba42f283b2815706dc000c1bb076e03840f5800101d6003c45680db06d202aa06dd0372056216c3db40ab83d622b400080cd016602ac0ee9070815707ac45680cd01660d6c00080eb017e02ac05e800f00e6036c09b8167152a077478f413787ea0814656813680e701cc5fa40db800203340a281eb115a02cc1ad80eb017e02ac05e840902ce036a0a2d0b710b6424206dc673211a3b6c21681451d462a5a066c0ef01d5) (ReplayFast.packedGroup 6 0xa045584059801e0abc04f803f0c2200cc0128005008e0abc1c7802f001e19d41b0909720f6180447a90b71bee04240bb80bd00b20114729863f0c0a14d47c3828301fa0a040bf8a9480b300bc33a8047004a001484b82af071e41ec47a8df7017a180485b817702120d843088033001e190c2cd86050a6a3e1c14180fd05022a5453080d504b629ba023c2af004a0e3c017800f00aa184404f8047000b0abc0078005008a2ed202ac02f00aa016402b804d0d0e02a202cc679005d01560178035005e0146343866f2045013e2e085bd0356160432240478d0e19bc811840b1fea0f4442d8dbd0222400a01ac6690d0219e480e40258b1616240078149006a08f439a830b008e15340124047803a052401a873506160abc017800f047a17f418a892f0c8a013c02381bd038e05fc2c587610866057401180830722193409e8054809f162415782a3022212b2023c047000e02aa023cf75115a013c21e4035855e014400984d3001e22d405a8035047a01640328109009a011a032c00f116a00d402880b5055e004c269823d00b200541ab81490b1a007403880470182315418c830f063a0194261846680e3469c7c6824d063a133a02cc01506ae05242c6854d124606240d98535061e10d42338c55234e130c145405180a216242c584790a9a248c022921319b200bc00e83b707c601640ae8011197e01c4043863d0316075c2c281530181021e5b9826315f101c657b889916dd016600e850f01ee3d3417b82e11989014600788b519b2035401a802f0bfa014415a83610f51014600785fd116a336402380d5047a00d411485890b1a00bc05e805102ba055c0a9814d0dce0a941f1807100b2170402b801d005e1a0466e4071803a003c2fe82af22a20614662805706be066202cc127053e004439183fd02fa3cb2028c0bd001e22d466c804701aa08f4084801d004e00d41ab81490b160abc287871f1e9a130c29a8c6d07d20234126878110ca020c017813d047e015c2de829f05c21cfc0d04047806a003c45a85fd051604dc04180d504f204f410285bd020200e611f86b5058500d600788b502920074157839103c2002c00484d3004e336401c853501aa042401a4039855e0e4400681e10b1a003c23380d5006a130c11e4035855e22b423d8f750816003c0388389087500be017800f0072003c2fe802f008e013401a836101620d7c7f24035805e003c0238051009a01640ab803480b317f40434047855e003c07281a317da0f8454f8561005e192c21c8047009a01645fd863d085e206440d90f900a202240b68083020611f421f8b450dae07a2044c0e517ea01cc29e84591a3e1f9202cc00f034601440ae808880a3003c017804d0bfa0162026c01d00a1011e007802f0073013401c801d02ba04dc0608aa9008d0136017801d055e1cbc09a802b008f1c3c023402f8346003c077802f007e0134023808880e30abc007847b115a102c0cc843a809b00bc01f80ef03460abc00780e500e201340438135005606340ae815706520a043bf404d8346003c0268089900a020a026c2af001e03940d18bed07c22a7c2b08089005e00fc03880ef087206340ae8bf500e62fec29e863d08b2013468f8a8c8113071c017803f00e205dc07781a3055e003c0728b55168a021c05e808905022d5c0b6807501062d6c31e81e5037a0ba439e835d22520bdc2248b6081130d847308feb085a3fd2043c3610569011e00e82af008e06340ae838f072216342c5800d08ce008a01fc01d007d00be00781a3055e027c0178109010e264c2ca85890b2610741ba82210fde04e41078234810f00bc007816d007101c60778059801e0abc0238039824a020a017c0ef007208a4017803480a705e40ad9130805f003c157809f0b12068c00e8047026e1cbc1d380c1005e066c05b839301120f540528223028a0edc0cc4039801e03bc0d1803500722d140b88a7480730abc02385e51ab900d609a8082805309e4041402382ee0424005800907d2316200ec14900a603bc084815b0a9a00d405f82af001e0a2c011809f0c8a0ea4892809b002a01c40fe80f5199200e400e4023806a042405f83d5014a056c2a68537055e003c1b0868101ca068c039819900be2fb45fa809b012e1c4c38d880507c200a40158bfb0fce07f4011815e80a70abc029887503e6085402981f3010e162c2cd82af10ea02fc0458035001e03bc15a836100b200ac0c6815d083a029c34380e503462fb45fa8bfb01b6017c07f86f104ed029e01a80bf056a0abc00780a7018a417c0d18072814f00d405f80bb048e0ad400780cf11ea41e4053907a819f00d405f80bb048e0ad40078df51bee029e340842d03462fb202cc2af00a621d4043859300b21a040d1852f06de04f202cc0bf055e014c045887501de00d402a80590cea068c05f8053055e022c01a887501de015402c8675019d0166054901a80ab430c84e885b20fd014e077811b01a2020c02980a70a6202fc02a8075035213242618059059a09c40dc80db817600d405f82af001e036a02ac11b01a2020c02980a701be034c02a87210242048c09ec2af001e207c4028615047d0486157836902420adc08f8367066e269202ac53100a9048e05f811b00a6029c06f80d1010614c409081230a1e0af4246813e81bf037c08d80d10106014c05380bf00b2))) (q (q (ReplayFast.packedGroup 6 0xd6c5ef804100b2003c06c405997ba028c0348017152a044c16888e080a7055c0a980530b6e322c2dd815706d205b40ae800107321c8c81e8f7f039e4012029c5fd0002194c2fd404f82ba05b4024802f07921a6c1f783f10502002484a8e2d029a02e478e85fd1cfa05ac0494049843a0f2434d816d02ba013c19683010502014c0ab807b029a0da41948057009216d406c832f17820b5c1ae404986d23ffc024832e80af00048f691810d3d014e1bf815d0002032402980cd00da44341b2809e80a70dfc000801f0bfa0dfc01983610002007c027830102da1a3c0bf832e809f0f241e5837f02ba000402980c9009e0334019868b01ca015634785b500a1014e0ae800102ae053402982e706d20f2434d80011ffe3c6c81c80490d162a5407281c302d61a7c7e385851cf5014e2da82cb00a31de40f2404f800236e41b2868b01c90136000815d023200241f7814b07961a6c00080cb01220574066820700ba013c0d38369009a05546b8404f97be2f741058b6c809b1924459836a80971ba4011403f807e1a6c1e58dc2807f37041df9026806700cc34d83cb1b6500ce6d883bf1fd500c633f8008800f00cc0008031027603245548007003d00d600086790069001e00080330196001c0964033807e00cc00080310716364c09d40478d16406a01fc03308b600f4345817a807b00048058687214d00ce33c867f000200cc22d80358d024022019c001006204ec01986830cf63fc434d8d931ffd00ce0188681000204ec6c9801a806319942fe402580020582004c025001200040318161021900960008009004a37846f583bd1be9009601283d3077e4252012d0a7078a421a00ac3451585002600080150012110422f40158002469c2ed8009002a0f2c7e781bf0bf616ec00140159252359c554869d0bf9002600a8033234e00247ec81c5203500260188025001100c68d38015006641e47de83850b7606fc7b84009802a00cc025800920f2354c3bb800120d600c41da4009926605e401f818f0016002489288c10b120e3c24a821680630574018802a806700546ea8df50b72176c01280790725009607985b90096354c3d0817900120e540b982310806043a00ac0151baa001401281730b8e17ac8d3896a804b00d4247803d1bf500561e98033004a001402389330096005401a84911dae04ac1d58f22808f00941e9804b099a011c00a84a6808f2154166403f893a1d32012c3d70bd6009401f8497047500fe1eb83d3004a428c0258179063e07647c8402587a6012c0128015007e05cc2e381d9000500fe0258025002a00d424790b1007b106c3754035a24e0ea42c48352804b00ac0b6815d1219005608481770806009429a84c1224e0ea400a8cea80670f4c000906a80633c4c0988dd4805f0004173402980520ef41e48ec280533b3c34d8ec6804f09ec011c37307960efc832401d8002058410e82488037000407890088027192402d80ec801f171c2dd801e801b36cc6f082011b21001e0ad80f310ed00160758001800e00bc00e82af001e003400281b7007e1cbc6c98001013e05cc014859c800b0034003815b005e0abc00780050b9e00f4223818d0726006c45a8149047a1cb408d8013004a0c742e54013855e00f41c980070696004c03f4005801e17f401780050046001c0c6808300ea05fc0a8402380461a1c33790028047425c33a8ffe800b008c019800700ea003400e82af001e015c04f80050c06471c2c685b50b82013c11e8357031a1b9c04180270c8a1d5447f82fd0da205440619038804f001c0c6808300ea003405e802f0b5e305421a83e305761b440a890388047003405e800708d200bc00e82af001e1844077818d00aa020c3408ff11c3239942d6808107ea00c41c387f30eda02540fb82ff034e051a006c0ef003a0304013800d00460a2a013c007003a0abc01f872f0c3e164c453805280470034011800702b600bc00e82af02ee05b40b9801b006a020c397808b00660ad429a86750d0e120c3da400d804600bc00685b90b7e006a006c023005e0abc0078393001600341f685fd0037006c01a8050801b007415783930012009c0068275000e003c0298933004a17f415781fd000e063408f402582b605dc4884023803a030400382af001e013445b85fd0b0a06340418023004a09d41c98009004e3bc40ad81490a6a11fc0e04025855e22dc003815b001e0e3445a89ad0292058c8d64023801e001c02685fd031a020c00e80c10b0a00bc157828b056a008c0b98005009e170434381510315008e01782b500aa01c2003c0ef005e011c02c8007009a006e03280352035001e02c82af004a0e3c017801b000e02ca00dc059008e0abc012838f005e006c032802300e31a046fa907911ea4252032c0350cea430a011c01b055e00941c78059005e1a0402b401b82120abc012838f00b2011c017801d203638647f882b51ffe0fd405e8e65003601c4781816b156218f455a8463083a1ce455d401b808e02f4732802f00b2406c01a801d1c320abc012838f1fe20fd46828177021214d45eb84d30046006c8ce8f0302d62ac431e8ab502ba03d466e4059808e0abc012838f005e003c308809f000a00cc02c901d1fe200fc15a8fff016602f408481771cca10b403280710a6a1814222863e80e3053426280d303dd0196183816b01fa) (ReplayFast.packedGroup 6 0x1fa027c027141a05bc543404380860004013800506d20584113850e809b0034023c00103d9010e006881f005501062de8196801b000c0024007861a0c4c0d940038006003c2fe4003800200340ae82e702da001c00f85c7008e000a003c027001e04dc00681570bfa001c021800107320102021c00f004e04dc0ab80010bfa001c103800d01e6105c20a82330f3d010600081610002003c2fe802706f6030c02f90690e7201ca013c005001e0da4070821d009900860128021000a003c1a8850f1e9a265a010c1a50042003c015816f152d008600781f480270694015401185d20b74576400f800203ac000839900860574013801302da00040d2824900fa01ec0a9814d02ae003409685230a4e33a4027800f0eba014c008400f829226f4010800f061a0c4c0f140218d421a7c4958041025e170432c802101d21ab414e40538eba171488186f501d1013e000829f073e1a8411281870eaa0a62021c16d0002009c0ab836900fa00340ae8649020e000c391900f039e4112020c0110dde03b2013c1a5000205b40ae824902d20334013836b009e00ce0008398804f1ac401384490081009e0b68001049205740b480cd0066003438086e90536009c0aa8ce70086000c0e8827d1b9e0d842388b71169217ba020c15d000205b41248169019a010417786e90bde009a027c16d0eb9010600f829b0e021d741b54029808204a4014404b8e360372023c6c71b6a0764804404180de012c0208f0c807b3ae475a869b1d6d00d601a86850cfe011a01ac0350079012e1e4869b1e35010e7628d7311ea3b2a020c0fb00dd00c6012850e805b00b442f80250196010c1ca858d1f0e21dc06480690d460524203402d808205341b184cd00360e0c01483e7023a0ebc01d8037005a25a4783879e805b00c400882b9005a02b41e483bd1ed100c60e7816700610126079812c805300a407340418756007a008c011085100ce000802f806612ba00dc001005e006a01fc0010192031c0338800806338341e48e04805f050c34d83c91ffd00b60e980ac8047000434f8b4b0d39005e00081148027019c02b401180921a6c1e49038801f0a7414f833b182d0036000815d02da0034025800f002204341b4801302a6225c2f780230efe005c2eb804e80470004086903300460d6c7fc402386d2005c2ec8fc103863fe200bc5fb233616ec00b8c8b0061004e025800102ba0044066816d021a003c01f86f50bde008a008c00f009605b4008807b0026171c8b1858923ae00b2009c011029a003c025800d02da0574000801306d200bc0a1804900a601040a48b0719aa139c0b584271e19014e025801306d2003c006816d02ba00040a18049008205240d28b0719aa139c1808bdf10062e9a009c011029a003c025800d02ba000402980130172106402a814307161a0c07283f31c4a0ef4710405582ba00ba009c15d02da0034025800f00220534029800105ce00040a1804907161a0c1cc8013129a0152029c053005e01241b4805581863354738816b1e21014e00080b900a6027c1b483350286010406b4053800200bc1168143009214bc1f2844d19d232940618052802300040ae811902da012c0078001019201542c4876b03bd003e008800f00b2148411b4059800204b202ac00100ee0e52007c00f002205740b48589001e0044025800d000205b40ae833500aa069412440558002050c024870b00023bb4029c1cf1edd012681683bd204d0106493835b077a40b2007c04b06d200340b68001021a003c0a9814d01b216dc64585bb002e052c018c8a51ee640c40e78ff6802f1534491400f80020574066816d021a012c0068033007e005c06c800f0061005e000816d021a00340ae80cd0066012c01f80cb0192021408b8113002e0104018c1db039e363a008c5fd00960da4025816d0002014c2e3824900ee21448df800701960324018809101320a5c02481591a562cd4210400782da000403b91bf10a2171c0ae815309ba0a7c008800700322fb41948bfb01c618f43824053854a012c006815d024e00040298153029a06d40a180550172030c3444055818640b47888e7106b605ac4c7817c80a70574000801f092e0722025c16d00020874124815702ba046402585fc809f1b5c0f2404b82ae05b4000821d049205740b480cd0066012c027836100aa000400482390eba12ec1b5404f809605b4000821d0492053c0ab815d019a05d4019836b009e002407c83610975013e17a85b50ef217ec1b085dd114a0c94115404b82da000410e824902ae03240ae82f3009a042c066817506d6013c2da87790095013e00080c9021603540658085075a1b6a026c16d0002092406485fd003e2aa40bf404982ba00440b6814106510036000837f0092023c027815d009200bc1e4869b06fe0004006838b1ffe1a0c35080e4801b05740b68049005e1a6c1bf800100a6016402d800d05e6013202dc00f19ce17ec2eb81e4801b01640aa869b009205740b6802f009e014c1e5837f001a097c022804d0eba33f202cc69b00920574017837f00a600cc1e58dc300b2073c6c84059809e1a6c024815d02da00bc1bf805300660da41e58dc306b62f7c00080cb01920214632804100b205646bf805b11c20a9c0358da280b71a6c024815d02da00bc027805300020324065808506fe00cc1b483cb1b86)) (q (ReplayFast.packedGroup 4 0x4401c80ec8023001400780010d420584006850f02f20834291869f008200b426f400b8002001400681610a1e003c117800b018e00dc79c89a500a5002e03080530016035405b400f800a00340008083009a00941f385fd02f200b4636801306d203540f381b1002222b402180350052019c018803f051a25cc05c8969001e00ec0a383c91fe5004e006804d0bfa020c00088051e9a0272008c005004a0ac400683e7009a05e463680010bfa00b404181e7036200a405786450022019c01881870eaa4742008c00d05fa0be41a68367220a0cdc322400f8d8a198c1be4007859e1c2c37a80151e9a003c000800d06d2020c0c082e105d20b745d8873900be001c1bc8347008a0cf41ab80110bfa064c599825b0036132c810400f802a3d344a4800f05d20b740b78a88801f003c0094015802a009c1758344802b0064023800d002a0b6417487431425005600c800d05c2005460a87010dea020c16e8bad15122eac082855f00a90056023801505d20b745d98739176100660068057003200cc0274057801a011c1aa834705d60052027c047002a0ba417283b90e722de200cc047004e0d1490982e51c9e006439c804e80ab0ffc27c40418c060102023c00f008d00ee01d82571c9100ee0b78a748063019c01d80528007000c0184053801a) (ReplayFast.packedGroup 3 0x3800f004a002c0a485fd08ca1d7400e800d0002032c064802f06d6000c34781b100121c6c1b0805f105202140cd8f390141000e0008005001605242fe8465000606c434e80230b6a189c46c400f800204cc005c0050006007400080110192007c55482e2800f00cc00880070b6a003c3478050800f0004006800f002a004400580070d3a175c0db80210026005c0218047060206047a683e705f6466c2fd8c6d208a00f48218c8b009500560068082802706940074011801a0004008804900550046000800f0d3e364c0008005001a05842878179001e119435082b10016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28918 : (runProg 6 (evenMask 217) (s28918,get4 s28918 0) p28918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h60 h64 h72 h78 h79 h80 h88 h100 h103 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have good : Claims4 f s28918 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7655 u88 88),(R u1 Z4 1)⟩,⟨Z1108,Z4982,Z1108,Z1108⟩,⟨Z1950,Z5745,Z1950,Z1950⟩,⟨(R u49 Z2682 49),(R Z6947 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3877,Z7761,(R u1 Z195 1)⟩,⟨Z1329,(R Z5241 u79 79),Z1329,Z1329⟩,⟨Z2165,Z6070,Z2165,Z2165⟩,⟨(R u64 Z2855 64),Z7145,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z518,Z4346,Z518,Z518⟩,⟨(R u29 Z1473 29),(R Z5464 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2264,(R Z6462 u88 88),Z2264,Z2264⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7336 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4576 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R Z5612 u100 100),Z1723,Z1723⟩,⟨(R (R Z2487 u80 80) u128 128),Z6772,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3424,Z7537,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R Z7676 u88 88),(R u65 Z31 65)⟩,⟨(R Z1144 u88 88),Z5008,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1978,(R Z5784 u100 100),Z1978,Z1978⟩,⟨Z2760,Z6992,Z2760,Z2760⟩⟩,⟨⟨(R Z298 u78 78),Z4095,Z7797,(R Z298 u78 78)⟩,⟨Z1358,(R Z5266 u79 79),Z1358,Z1358⟩,⟨Z2186,Z6154,Z2186,Z2186⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7203 u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4392 u103 103),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1500,Z5494,Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6538,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7371,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z934,(R Z4643 u103 103),Z934,Z934⟩,⟨Z1788,Z5645,Z1788,Z1788⟩,⟨(R u113 Z2518 113),Z6808,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,Z7559,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,Z7706,(R u65 Z67 65)⟩,⟨Z1172,(R Z5031 u103 103),Z1172,Z1172⟩,⟨Z2036,Z5838,Z2036,Z2036⟩,⟨Z2782,Z7054,Z2782,Z2782⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4212 u79 79),Z7830,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1406,(R (R Z5288 u79 79) u103 103),Z1406,Z1406⟩,⟨Z2217,Z6254,Z2217,Z2217⟩,⟨Z2979,Z7245,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z583 16),Z4463,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R Z1552 u78 78),Z5536,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6610,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7495,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R u20 Z993 20),Z4704,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1826,(R Z5680 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z6829,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3542,Z7595,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,Z7736,(R u65 Z115 65)⟩,⟨(R u20 Z1212 20),(R Z5213 u79 79),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2116 109),Z5986,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2831 127),(R Z7108 u88 88),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4240 u79 79),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u60 Z1426 60),(R Z5433 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,⟨(R u127 Z3042 127),Z7279,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z617 u80 80),Z4534,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u64 (R u16 Z1626 16) 64),Z5582,(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,⟨(R u45 Z2397 45),(R Z6736 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3351,Z7515,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4956 u100 100),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u45 Z1873 45),Z5720,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),Z6851,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,(R Z7634 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R Z7661 u88 88),(R u65 Z19 65)⟩,⟨Z1117,Z4986,Z1117,Z1117⟩,⟨Z1960,(R (R Z5762 u100 100) u103 103),Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z6951,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4056 u79 79),Z7773,(R u65 Z232 65)⟩,⟨Z1336,(R Z5247 u79 79),Z1336,Z1336⟩,⟨Z2173,Z6086,Z2173,Z2173⟩,⟨Z2859,Z7158,Z2859,Z2859⟩⟩,⟨⟨Z531,Z4354,Z531,Z531⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5471 u100 100),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2281,(R Z6478 u88 88),Z2281,Z2281⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7346,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4590 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z5621,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6793,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,Z7542,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,Z7689,(R u1 Z36 1)⟩,⟨Z1148,(R Z5014 u100 100),Z1148,Z1148⟩,⟨Z1987,Z5800,Z1987,Z1987⟩,⟨Z2768,Z7002,Z2768,Z2768⟩⟩,⟨⟨Z320,Z4104,Z7804,Z320⟩,⟨Z1374,(R (R Z5271 u79 79) u100 100),Z1374,Z1374⟩,⟨Z2197,(R Z6186 u88 88),Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z7212,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z566 16),Z4414,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1505 29),Z5501,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6547,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3209 u125 125),Z7383,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z954,Z4656,Z954,Z954⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5655 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,(R Z7571 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,Z7715,(R u65 Z71 65)⟩,⟨Z1190,Z5037,Z1190,Z1190⟩,⟨(R Z2054 u8 8),Z5845,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2786,Z7085,Z2786,Z2786⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z4222 u79 79) u103 103),Z7840,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1410,(R Z5294 u79 79),Z1410,Z1410⟩,⟨Z2222,Z6278,Z2222,Z2222⟩,⟨Z2991,Z7252,Z2991,Z2991⟩⟩,⟨⟨Z595,(R Z4514 u100 100),Z595,Z595⟩,⟨(R u29 Z1565 29),(R Z5546 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z6654,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,(R Z7502 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z997 20),(R Z4923 u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1830,Z5700,Z1830,Z1830⟩,⟨Z2574,Z6833,Z2574,Z2574⟩,⟨Z3563,Z7600,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,Z7742,(R u65 Z125 65)⟩,⟨(R Z1225 u8 8),(R Z5218 u79 79),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2136,Z6006,Z2136,Z2136⟩,⟨(R u64 Z2842 64),Z7125,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z489,Z4314,Z489,Z489⟩,⟨(R u60 Z1432 60),Z5439,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2247,Z6410,Z2247,Z2247⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7308 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4539,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5593,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2435,Z6748,Z2435,Z2435⟩,⟨Z3372,Z7522,Z3372,Z3372⟩⟩,⟨⟨(R u29 Z1044 29),Z4960,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),(R Z5726 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),Z6857,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3595,(R Z7640 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R Z7667 u88 88),(R u65 Z23 65)⟩,⟨Z1121,Z4997,Z1121,Z1121⟩,⟨Z1968,(R Z5769 u100 100),Z1968,Z1968⟩,⟨Z2734,Z6965,Z2734,Z2734⟩⟩,⟨⟨Z247,Z4070,Z7778,Z247⟩,⟨Z1347,(R Z5256 u79 79),Z1347,Z1347⟩,⟨Z2177,Z6118,Z2177,Z2177⟩,⟨Z2869,Z7174,Z2869,Z2869⟩⟩,⟨⟨Z538,Z4370,Z538,Z538⟩,⟨(R u93 Z1487 93),Z5476,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6498,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u60 Z3076 60),Z7356,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z908,Z4603,Z908,Z908⟩,⟨(R Z1760 u100 100),(R Z5630 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2510 113),Z6797,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,Z7547,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,Z7694,(R u1 Z42 1)⟩,⟨Z1154,(R Z5019 u100 100),Z1154,Z1154⟩,⟨Z1999,Z5809,Z1999,Z1999⟩,⟨Z2773,Z7010,Z2773,Z2773⟩⟩,⟨⟨(R Z325 u8 8),Z4115,Z7809,(R Z325 u8 8)⟩,⟨Z1383,(R (R Z5277 u79 79) u103 103),Z1383,Z1383⟩,⟨Z2205,Z6206,Z2205,Z2205⟩,⟨Z2946,(R Z7233 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z570 16),Z4442,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1509 29),Z5519,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),Z6571,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7390,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4675,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1817 u103 103),Z5659,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),(R Z6819 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,Z7582,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,Z7720,(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),Z5045,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u72 Z2071 72),Z5858,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2810,Z7089,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z441 65),(R Z4231 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R Z5301 u79 79),Z1414,Z1414⟩,⟨Z2232,Z6358,Z2232,Z2232⟩,⟨(R Z2995 u124 124),Z7262,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z605,(R Z4522 u103 103),Z605,Z605⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5560 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2361 109),Z6674,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3323,(R Z7506 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4928 u79 79),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1834,(R Z5710 u100 100),Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6841,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3569,Z7609,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,Z7748,(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z6030,Z2156,Z2156⟩,⟨Z2846,Z7131,Z2846,Z2846⟩⟩,⟨⟨Z501,(R Z4330 u100 100),Z501,Z501⟩,⟨Z1445,Z5449,Z1445,Z1445⟩,⟨(R u60 Z2252 60),Z6426,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7312,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4548,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5601,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u64 (R u16 Z2455 16) 64),Z6755,(R u64 (R u16 Z2455 16) 64),(R u64 (R u16 Z2455 16) 64)⟩,⟨Z3384,Z7526,Z3384,Z3384⟩⟩,⟨⟨(R u93 Z1082 93),Z4968,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z5732,Z1937,Z1937⟩,⟨(R u20 Z2647 20),Z6863,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3633,(R Z7646 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R Z7671 u88 88),(R u65 Z27 65)⟩,⟨Z1140,(R Z5004 u103 103),Z1140,Z1140⟩,⟨Z1973,(R Z5775 u100 100),Z1973,Z1973⟩,⟨Z2750,(R Z6976 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z277 72),(R Z4082 u100 100),Z7784,(R u72 Z277 72)⟩,⟨Z1354,(R Z5261 u79 79),Z1354,Z1354⟩,⟨Z2182,Z6134,Z2182,Z2182⟩,⟨(R (R Z2888 u88 88) u128 128),Z7182,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z547,(R Z4382 u100 100),Z547,Z547⟩,⟨(R u93 Z1493 93),(R Z5484 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),Z6514,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3158,Z7363,Z3158,Z3158⟩⟩,⟨⟨(R Z930 u84 84),(R Z4627 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z6801,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,Z7552,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,Z7699,(R u65 Z63 65)⟩,⟨Z1167,Z5024,Z1167,Z1167⟩,⟨Z2030,(R Z5826 u103 103),Z2030,Z2030⟩,⟨Z2777,Z7022,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z380 72),(R Z4196 u79 79),Z7820,(R u72 Z380 72)⟩,⟨Z1394,(R Z5281 u79 79),Z1394,Z1394⟩,⟨Z2212,Z6238,Z2212,Z2212⟩,⟨(R u60 Z2961 60),Z7240,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4452,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1530 93),Z5527,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z6582,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7491,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z988,Z4695,Z988,Z988⟩,⟨Z1822,(R Z5668 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R Z6823 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3534,Z7590,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,Z7730,(R u1 Z101 1)⟩,⟨Z1203,(R Z5208 u79 79),Z1203,Z1203⟩,⟨(R u45 Z2084 45),Z5966,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2818 127),Z7093,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4235 u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u60 Z1420 60),Z5418,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2238,Z6370,Z2238,Z2238⟩,⟨(R u60 Z3009 60),Z7269,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4527,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1606,Z5572,Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6724,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R Z7510 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4932 u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1838,(R Z5715 u100 100),Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z6846,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3575,Z7618,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3868,Z7754,(R Z163 u8 8)⟩,⟨Z1307,(R Z5236 u79 79),Z1307,Z1307⟩,⟨Z2160,(R Z6054 u88 88),Z2160,Z2160⟩,⟨(R u64 Z2851 64),Z7138,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z509,Z4336,Z509,Z509⟩,⟨(R (R Z1463 u84 84) u124 124),Z5458,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2258 60),Z6438,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3061 60),Z7317,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4563 u100 100),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),Z6759,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3390,Z7533,Z3390,Z3390⟩⟩,⟨⟨Z1096,Z4977,Z1096,Z1096⟩,⟨Z1946,Z5738,Z1946,Z1946⟩,⟨(R (R Z2677 u84 84) u100 100),Z6871,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3642,(R Z7650 u88 88),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7656 u88 88),(R u1 Z5 1)⟩,⟨Z1111,(R Z4983 u103 103),Z1111,Z1111⟩,⟨Z1951,Z5748,Z1951,Z1951⟩,⟨(R u113 Z2708 113),Z6948,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3878,Z7769,(R Z218 u13 13)⟩,⟨Z1330,(R Z5242 u79 79),Z1330,Z1330⟩,⟨Z2166,Z6074,Z2166,Z2166⟩,⟨Z2856,Z7146,Z2856,Z2856⟩⟩,⟨⟨Z519,Z4350,Z519,Z519⟩,⟨(R u29 Z1474 29),(R Z5467 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,(R Z6466 u88 88),Z2269,Z2269⟩,⟨(R u60 Z3066 60),(R Z7337 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4582 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R Z5613 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2498 49),Z6773,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3427,Z7539,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7678 u88 88),(R u65 Z32 65)⟩,⟨(R Z1145 u88 88),Z5010,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1981,(R Z5791 u103 103),Z1981,Z1981⟩,⟨Z2762,Z6994,Z2762,Z2762⟩⟩,⟨⟨Z300,Z4096,Z7798,Z300⟩,⟨Z1359,(R (R Z5268 u79 79) u100 100),Z1359,Z1359⟩,⟨Z2187,Z6170,Z2187,Z2187⟩,⟨Z2893,Z7206,Z2893,Z2893⟩⟩,⟨⟨(R Z563 u79 79),Z4402,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1501 29),Z5495,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6542,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7372,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z936,Z4651,Z936,Z936⟩,⟨Z1789,Z5648,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6809,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R Z7567 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7707,(R u65 Z68 65)⟩,⟨Z1173,(R Z5032 u103 103),Z1173,Z1173⟩,⟨Z2042,Z5839,Z2042,Z2042⟩,⟨Z2783,Z7082,Z2783,Z2783⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z4215 u79 79) u100 100),Z7833,(R (R u72 Z401 72) u80 80)⟩,⟨Z1407,(R (R Z5290 u79 79) u103 103),Z1407,Z1407⟩,⟨Z2218,Z6258,Z2218,Z2218⟩,⟨Z2982,Z7248,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z584 16),Z4471,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1554 29),Z5537,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2337 45),Z6614,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7496,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R u20 Z994 20),Z4714,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1827,(R Z5682 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z6830,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3543,Z7597,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,Z7738,(R u65 Z116 65)⟩,⟨(R u20 Z1214 20),(R Z5215 u79 79),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2121 109),Z5990,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),(R Z7109 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4246 u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5434,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2244,Z6394,Z2244,Z2244⟩,⟨(R u127 Z3043 127),Z7280,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4535,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5587,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 Z2409 109),Z6738,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z7516,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z1013 20),Z4957,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u109 Z1905 109),Z5721,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6853,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3591,(R Z7635 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R Z7662 u88 88),(R u65 Z20 65)⟩,⟨Z1118,Z4987,Z1118,Z1118⟩,⟨Z1962,(R (R Z5763 u100 100) u103 103),Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6952,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4062,Z7774,(R u65 Z233 65)⟩,⟨Z1342,(R (R Z5248 u79 79) u100 100),Z1342,Z1342⟩,⟨Z2174,Z6090,Z2174,Z2174⟩,⟨(R u64 Z2860 64),Z7159,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z533,Z4356,Z533,Z533⟩,⟨(R u93 Z1484 93),(R Z5473 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6482 u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7347,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z883,(R Z4591 u103 103),Z883,Z883⟩,⟨Z1756,Z5623,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z6794 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,Z7543,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7690,(R u1 Z37 1)⟩,⟨Z1149,(R Z5015 u100 100),Z1149,Z1149⟩,⟨Z1995,Z5803,Z1995,Z1995⟩,⟨Z2769,Z7003,Z2769,Z2769⟩⟩,⟨⟨(R Z321 u8 8),Z4106,Z7805,(R Z321 u8 8)⟩,⟨Z1380,(R (R Z5272 u79 79) u100 100),Z1380,Z1380⟩,⟨Z2198,Z6194,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7221,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z567,(R Z4430 u100 100),Z567,Z567⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5504,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2319 109),Z6550,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u127 Z3254 127),Z7384,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z962,Z4660,Z962,Z962⟩,⟨(R (R Z1813 u100 100) u103 103),Z5656,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2525 49),Z6813,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,(R Z7572 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z87,Z3741,Z7716,Z87⟩,⟨Z1193,Z5038,Z1193,Z1193⟩,⟨(R Z2055 u8 8),Z5848,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2787,Z7086,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z4223 u79 79) u103 103),Z7844,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1411,(R Z5296 u79 79),Z1411,Z1411⟩,⟨Z2223,Z6282,Z2223,Z2223⟩,⟨Z2992,Z7257,Z2992,Z2992⟩⟩,⟨⟨Z599,(R Z4515 u100 100),Z599,Z599⟩,⟨(R u29 Z1567 29),(R Z5549 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z6658,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,(R Z7503 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z998 20),(R Z4924 u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1831,Z5703,Z1831,Z1831⟩,⟨Z2575,Z6834,Z2575,Z2575⟩,⟨Z3564,Z7605,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7743,(R u65 Z126 65)⟩,⟨Z1254,(R Z5220 u79 79),Z1254,Z1254⟩,⟨Z2146,Z6010,Z2146,Z2146⟩,⟨Z2843,Z7128,Z2843,Z2843⟩⟩,⟨⟨Z495,Z4316,Z495,Z495⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5441,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u60 Z2248 60),Z6414,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3054 60),Z7309,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z729 16),Z4540,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5598 u100 100),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u64 (R u16 Z2451 16) 64),Z6750,(R u64 (R u16 Z2451 16) 64),(R u64 (R u16 Z2451 16) 64)⟩,⟨Z3373,Z7523,Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1070 93),Z4961,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R Z5727 u103 103),Z1924,Z1924⟩,⟨Z2628,Z6858,Z2628,Z2628⟩,⟨Z3596,(R Z7643 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R Z7668 u88 88),(R u65 Z24 65)⟩,⟨Z1127,Z4998,Z1127,Z1127⟩,⟨Z1969,(R Z5770 u100 100),Z1969,Z1969⟩,⟨Z2744,Z6968,Z2744,Z2744⟩⟩,⟨⟨(R u14 Z267 14),Z4071,Z7779,(R u14 Z267 14)⟩,⟨Z1348,(R (R Z5258 u79 79) u100 100),Z1348,Z1348⟩,⟨Z2178,(R Z6122 u88 88),Z2178,Z2178⟩,⟨Z2872,Z7177,Z2872,Z2872⟩⟩,⟨⟨Z541,Z4378,Z541,Z541⟩,⟨(R u93 Z1489 93),Z5477,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6502,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7357,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z926,Z4608,Z926,Z926⟩,⟨(R Z1761 u100 100),Z5633,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2511 113),Z6798,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,Z7548,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7695,(R u1 Z44 1)⟩,⟨Z1155,(R Z5021 u103 103),Z1155,Z1155⟩,⟨Z2001,Z5812,Z2001,Z2001⟩,⟨Z2774,Z7011,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z329 72),Z4116,Z7810,(R u72 Z329 72)⟩,⟨Z1384,(R Z5278 u79 79),Z1384,Z1384⟩,⟨Z2209,Z6210,Z2209,Z2209⟩,⟨(R u60 Z2950 60),(R Z7235 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4446,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5521,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2326 109),Z6574,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7392,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z984 u84 84),Z4676,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1819,Z5661,Z1819,Z1819⟩,⟨(R u49 Z2532 49),(R Z6820 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3530,Z7584,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7721,(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),Z5047,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u72 Z2072 72),Z5864,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R Z2812 u63 63),Z7090,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4232 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1415 20),(R Z5303 u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2235,Z6359,Z2235,Z2235⟩,⟨(R Z2996 u124 124),Z7265,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z606,(R Z4523 u103 103),Z606,Z606⟩,⟨(R u93 Z1590 93),(R Z5561 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z6678,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,(R Z7507 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z4929 u79 79) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1835,(R Z5711 u100 100),Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6842,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3570,Z7612,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,Z7749,(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),(R Z5230 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2157,Z6034,Z2157,Z2157⟩,⟨Z2847,Z7132,Z2847,Z2847⟩⟩,⟨⟨(R Z506 u78 78),(R Z4332 u100 100),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1451,(R Z5454 u100 100),Z1451,Z1451⟩,⟨Z2253,Z6427,Z2253,Z2253⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7313,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4556 u100 100),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5602,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2466,Z6756,Z2466,Z2466⟩,⟨Z3385,Z7528,Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4971 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z5733,Z1940,Z1940⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6864,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z3635,(R Z7647 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R Z7673 u88 88),(R u65 Z28 65)⟩,⟨Z1141,Z5005,Z1141,Z1141⟩,⟨Z1974,(R Z5777 u100 100),Z1974,Z1974⟩,⟨Z2753,(R Z6979 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z285 72),(R Z4084 u100 100),Z7785,(R u72 Z285 72)⟩,⟨Z1355,(R Z5262 u79 79),Z1355,Z1355⟩,⟨Z2183,Z6138,Z2183,Z2183⟩,⟨(R Z2889 u88 88),Z7183,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z548,(R Z4384 u100 100),Z548,Z548⟩,⟨(R u93 Z1494 93),(R Z5486 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2307 45),Z6518,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3169 64),Z7364,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4630 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1770,Z5639,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6803,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,Z7553,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,Z7700,(R u65 Z64 65)⟩,⟨Z1169,Z5025,Z1169,Z1169⟩,⟨Z2031,(R Z5828 u103 103),Z2031,Z2031⟩,⟨Z2778,Z7028,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z383 72),(R Z4202 u79 79),Z7821,(R u72 Z383 72)⟩,⟨Z1395,(R Z5283 u79 79),Z1395,Z1395⟩,⟨Z2213,Z6242,Z2213,Z2213⟩,⟨(R u60 Z2962 60),Z7241,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4454,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1531 93),(R Z5532 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6586,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7492,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u20 Z990 20),Z4696,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1823,(R Z5670 u100 100),Z1823,Z1823⟩,⟨(R u113 Z2552 113),(R Z6824 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3536,Z7591,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,Z7733,(R u1 Z102 1)⟩,⟨Z1205,(R Z5209 u79 79),Z1205,Z1205⟩,⟨(R u45 Z2095 45),Z5974,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2820,(R Z7095 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u14 Z471 14),(R Z4236 u79 79),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5422,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2239,Z6378,Z2239,Z2239⟩,⟨(R Z3025 u63 63),Z7272,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z613 u80 80),Z4528,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u16 Z1623 16),Z5573,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2384 45),Z6725,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3335,Z7512,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1006 20),(R Z4933 u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1839,(R Z5717 u103 103),Z1839,Z1839⟩,⟨(R u113 Z2604 113),Z6848,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3577,Z7620,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3873,Z7755,(R u72 Z172 72)⟩,⟨Z1323,(R (R Z5237 u79 79) u100 100),Z1323,Z1323⟩,⟨Z2161,Z6058,Z2161,Z2161⟩,⟨Z2852,Z7139,Z2852,Z2852⟩⟩,⟨⟨(R Z510 u78 78),(R Z4338 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5459,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2259 60),(R Z6450 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3062 60),Z7318,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4567 u100 100),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5609 u100 100) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6768,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3413,Z7534,Z3413,Z3413⟩⟩,⟨⟨Z1099,Z4979,Z1099,Z1099⟩,⟨Z1947,Z5739,Z1947,Z1947⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6875,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,⟨Z3644,(R Z7652 u88 88),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3652,(R Z7657 u88 88),(R u1 Z12 1)⟩,⟨Z1114,Z4984,Z1114,Z1114⟩,⟨Z1954,(R (R Z5753 u100 100) u103 103),Z1954,Z1954⟩,⟨(R u113 Z2713 113),Z6949,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,Z7770,(R u65 Z221 65)⟩,⟨Z1333,(R Z5243 u79 79),Z1333,Z1333⟩,⟨Z2170,Z6078,Z2170,Z2170⟩,⟨(R u64 Z2857 64),Z7149,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z522,Z4351,Z522,Z522⟩,⟨(R u29 Z1477 29),(R Z5468 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2272,(R Z6470 u88 88),Z2272,Z2272⟩,⟨(R u60 Z3067 60),(R Z7339 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4583 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z5615 u100 100),Z1736,Z1736⟩,⟨(R u49 Z2499 49),Z6774,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3451,Z7540,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R Z7680 u88 88),(R u65 Z34 65)⟩,⟨Z1146,(R Z5012 u100 100),Z1146,Z1146⟩,⟨Z1983,(R Z5792 u103 103),Z1983,Z1983⟩,⟨Z2763,Z6995,Z2763,Z2763⟩⟩,⟨⟨Z316,Z4099,Z7800,Z316⟩,⟨Z1360,(R (R (R Z5269 u79 79) u100 100) u103 103),Z1360,Z1360⟩,⟨Z2188,Z6178,Z2188,Z2188⟩,⟨(R u113 Z2921 113),Z7207,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z564 u79 79),Z4403,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1502 29),Z5497,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6543,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7374,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u20 Z941 20),Z4652,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1791,(R Z5653 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2521 113),Z6810,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3501,(R Z7568 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,Z7709,(R u65 Z69 65)⟩,⟨Z1174,(R Z5034 u103 103),Z1174,Z1174⟩,⟨Z2047,Z5841,Z2047,Z2047⟩,⟨Z2784,(R Z7083 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4219 u79 79),Z7834,(R (R u72 Z402 72) u88 88)⟩,⟨Z1408,(R Z5292 u79 79),Z1408,Z1408⟩,⟨Z2219,Z6270,Z2219,Z2219⟩,⟨Z2989,Z7249,Z2989,Z2989⟩⟩,⟨⟨Z593,Z4495,Z593,Z593⟩,⟨(R u29 Z1555 29),Z5538,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6630,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7498,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u20 Z995 20),Z4716,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6831,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3550,Z7598,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,Z7739,(R u65 Z117 65)⟩,⟨Z1216,(R Z5216 u79 79),Z1216,Z1216⟩,⟨(R u109 Z2122 109),Z5994,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R Z7112 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z483,(R Z4247 u79 79),Z483,Z483⟩,⟨(R u60 Z1429 60),Z5436,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2245 60),(R Z6402 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u127 Z3044 127),Z7285,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4536,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5588 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6742,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3359,Z7517,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z1014 20),(R Z4958 u103 103),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u109 Z1906 109),Z5723,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2615 113),Z6854,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3593,(R Z7637 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R Z7663 u88 88),(R u65 Z21 65)⟩,⟨Z1119,Z4989,Z1119,Z1119⟩,⟨Z1963,(R (R Z5764 u100 100) u103 103),Z1963,Z1963⟩,⟨(R u113 Z2726 113),Z6953,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4063,Z7776,(R u65 Z239 65)⟩,⟨Z1344,(R (R Z5250 u79 79) u103 103),Z1344,Z1344⟩,⟨Z2175,Z6106,Z2175,Z2175⟩,⟨Z2863,Z7160,Z2863,Z2863⟩⟩,⟨⟨Z534,Z4362,Z534,Z534⟩,⟨(R u93 Z1485 93),Z5474,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2291 u124 124),(R Z6486 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7353,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4592 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1758,(R Z5627 u103 103),Z1758,Z1758⟩,⟨(R u113 Z2508 113),Z6795,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,Z7544,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7691,(R u1 Z39 1)⟩,⟨Z1151,(R Z5016 u100 100),Z1151,Z1151⟩,⟨Z1996,Z5805,Z1996,Z1996⟩,⟨Z2771,Z7004,Z2771,Z2771⟩⟩,⟨⟨(R Z322 u8 8),Z4108,Z7806,(R Z322 u8 8)⟩,⟨Z1381,(R (R Z5273 u79 79) u100 100),Z1381,Z1381⟩,⟨Z2199,Z6198,Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z7224,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z568,(R Z4438 u103 103),Z568,Z568⟩,⟨(R u29 Z1507 29),Z5510,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),Z6554,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u127 Z3255 127),Z7385,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z979,Z4666,Z979,Z979⟩,⟨(R (R Z1814 u100 100) u103 103),Z5657,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),Z6815,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3508,(R Z7575 u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7718,Z88⟩,⟨(R Z1195 u88 88),Z5040,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2056 u8 8),Z5853,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2797,Z7087,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4224 u79 79) u103 103),Z7846,(R u1 Z408 1)⟩,⟨Z1412,(R Z5298 u79 79),Z1412,Z1412⟩,⟨Z2224,Z6350,Z2224,Z2224⟩,⟨(R Z2993 u124 124),Z7258,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z600,(R Z4516 u100 100),Z600,Z600⟩,⟨(R u93 Z1580 93),Z5554,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),Z6662,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,(R Z7504 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z999 20),(R Z4926 u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1832,(R Z5708 u100 100),Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z6839,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3566,Z7606,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7745,(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R Z5224 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,Z6014,Z2150,Z2150⟩,⟨Z2844,Z7129,Z2844,Z2844⟩⟩,⟨⟨Z499,Z4318,Z499,Z499⟩,⟨Z1440,Z5443,Z1440,Z1440⟩,⟨(R u60 Z2250 60),Z6418,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3055 60),Z7310,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z750 u13 13),Z4546,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1659,Z5599,Z1659,Z1659⟩,⟨(R u16 Z2453 16),Z6751,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3375,Z7524,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1076 93),Z4962,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,(R Z5728 u103 103),Z1930,Z1930⟩,⟨(R u60 Z2645 60),Z6860,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3613,(R Z7644 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,(R Z7669 u88 88),(R u65 Z25 65)⟩,⟨Z1138,(R Z5002 u100 100),Z1138,Z1138⟩,⟨Z1971,(R Z5772 u100 100),Z1971,Z1971⟩,⟨Z2748,(R Z6971 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z270 u8 8),Z4079,Z7782,(R Z270 u8 8)⟩,⟨Z1349,(R Z5259 u79 79),Z1349,Z1349⟩,⟨Z2179,Z6126,Z2179,Z2179⟩,⟨Z2878,Z7179,Z2878,Z2878⟩⟩,⟨⟨Z542,Z4379,Z542,Z542⟩,⟨(R u93 Z1490 93),Z5479,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6510,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7359,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z927,Z4615,Z927,Z927⟩,⟨(R Z1762 u100 100),Z5634,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2512 113),Z6799,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,Z7549,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7697,(R u1 Z45 1)⟩,⟨Z1158,Z5022,Z1158,Z1158⟩,⟨Z2002,(R Z5819 u103 103),Z2002,Z2002⟩,⟨Z2775,Z7016,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z332 72),(R Z4194 u79 79),Z7818,(R u72 Z332 72)⟩,⟨Z1385,(R Z5279 u79 79),Z1385,Z1385⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨(R u60 Z2958 60),Z7238,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4450,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1527 93),(R Z5524 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6578,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7489 u88 88),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4687,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1820,(R Z5665 u100 100),Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R Z6821 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3531,Z7585,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,Z7725,(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),Z5049,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u72 Z2076 72),Z5954,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u127 Z2815 127),Z7091,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z455,(R Z4233 u79 79),Z455,Z455⟩,⟨(R u60 Z1417 60),(R Z5305 u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2236,Z6362,Z2236,Z2236⟩,⟨(R Z2998 u124 124),Z7266,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z607,(R Z4524 u103 103),Z607,Z607⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5562 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R Z2381 u78 78),Z6682,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3327,(R Z7508 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u20 Z1003 20),(R Z4930 u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1836,(R Z5712 u100 100),Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z6843,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3572,Z7613,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7750,Z141⟩,⟨(R u93 Z1292 93),(R Z5231 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2158,Z6046,Z2158,Z2158⟩,⟨(R u64 Z2849 64),Z7134,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4333,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5455,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2254 60),Z6430,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7314,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4558 u100 100) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5603,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,Z6757,Z2472,Z2472⟩,⟨Z3386,Z7531,Z3386,Z3386⟩⟩,⟨⟨Z1091,Z4972,Z1091,Z1091⟩,⟨Z1943,Z5734,Z1943,Z1943⟩,⟨(R (R Z2675 u100 100) u124 124),Z6869,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,⟨Z3639,(R Z7648 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R Z7674 u88 88),(R u65 Z29 65)⟩,⟨(R Z1142 u88 88),Z5006,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,(R Z5779 u100 100),Z1975,Z1975⟩,⟨Z2754,Z6986,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z286 72),Z4087,Z7787,(R u72 Z286 72)⟩,⟨Z1356,(R Z5263 u79 79),Z1356,Z1356⟩,⟨Z2184,Z6146,Z2184,Z2184⟩,⟨(R (R Z2890 u88 88) u128 128),Z7185,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z559 u79 79),Z4388,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1496 93),Z5490,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2309 45),Z6534,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3183,Z7365,Z3183,Z3183⟩⟩,⟨⟨(R Z932 u84 84),(R Z4631 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1782,Z5641,Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z6806 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3469,Z7554,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,Z7702,(R u65 Z65 65)⟩,⟨Z1170,Z5027,Z1170,Z1170⟩,⟨Z2032,(R Z5830 u103 103),Z2032,Z2032⟩,⟨Z2780,Z7029,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z386 72),(R Z4210 u79 79),Z7823,(R u72 Z386 72)⟩,⟨Z1396,(R (R Z5285 u79 79) u103 103),Z1396,Z1396⟩,⟨Z2214,(R Z6246 u88 88),Z2214,Z2214⟩,⟨Z2965,Z7242,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z578 16),Z4456,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1533 93),Z5533,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6587,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7493,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u20 Z991 20),Z4702,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1824,Z5675,Z1824,Z1824⟩,⟨(R u113 Z2553 113),(R Z6825 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3538,Z7592,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,Z7734,(R u1 Z103 1)⟩,⟨(R u20 Z1206 20),(R Z5211 u79 79),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2110 109),Z5978,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z2822 127),Z7096,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4238 u79 79),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u60 Z1423 60),(R Z5423 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2240,Z6379,Z2240,Z2240⟩,⟨(R u127 Z3037 127),Z7275,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4531,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u64 Z1624 64),Z5577,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2393 45),Z6734,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3337,Z7513,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4935 u79 79),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1843,Z5718,Z1843,Z1843⟩,⟨(R u113 Z2605 113),Z6849,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3578,Z7625,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3875,Z7756,(R u72 Z178 72)⟩,⟨Z1327,(R (R Z5239 u79 79) u103 103),Z1327,Z1327⟩,⟨Z2162,Z6062,Z2162,Z2162⟩,⟨Z2853,Z7140,Z2853,Z2853⟩⟩,⟨⟨(R Z511 u78 78),(R Z4339 u103 103),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5460,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 Z2261 60),(R Z6454 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7325,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4571 u100 100),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5610 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6769,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3417,Z7535,Z3417,Z3417⟩⟩,⟨⟨Z1105,Z4980,Z1105,Z1105⟩,⟨Z1948,Z5741,Z1948,Z1948⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6876,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,⟨Z3645,(R Z7653 u88 88),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R Z7660 u88 88),(R u1 Z18 1)⟩,⟨Z1116,Z4985,Z1116,Z1116⟩,⟨Z1957,(R Z5756 u100 100),Z1957,Z1957⟩,⟨(R u113 Z2714 113),Z6950,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7771,(R u65 Z227 65)⟩,⟨Z1335,(R Z5245 u79 79),Z1335,Z1335⟩,⟨Z2171,Z6082,Z2171,Z2171⟩,⟨(R u64 Z2858 64),Z7152,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z528,Z4352,Z528,Z528⟩,⟨(R u29 Z1481 29),(R Z5469 u100 100),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2275,(R Z6474 u88 88),Z2275,Z2275⟩,⟨(R u60 Z3068 60),(R Z7340 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4584 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z5620,Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6776,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,Z7541,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3696,Z7688,Z35⟩,⟨(R Z1147 u88 88),(R (R Z5013 u100 100) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1984,Z5798,Z1984,Z1984⟩,⟨Z2764,Z6996,Z2764,Z2764⟩⟩,⟨⟨Z319,Z4103,Z7803,Z319⟩,⟨Z1368,(R (R Z5270 u79 79) u100 100),Z1368,Z1368⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z7209,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5499,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2317 109),Z6546,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7377,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z953,Z4655,Z953,Z953⟩,⟨Z1811,Z5654,Z1811,Z1811⟩,⟨Z2522,Z6811,Z2522,Z2522⟩,⟨Z3503,(R Z7570 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z7712,(R u65 Z70 65)⟩,⟨Z1186,Z5036,Z1186,Z1186⟩,⟨(R Z2053 u8 8),Z5843,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2785,Z7084,Z2785,Z2785⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4220 u79 79),Z7835,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1409,(R Z5293 u79 79),Z1409,Z1409⟩,⟨Z2220,Z6274,Z2220,Z2220⟩,⟨Z2990,Z7251,Z2990,Z2990⟩⟩,⟨⟨Z594,Z4496,Z594,Z594⟩,⟨(R u29 Z1564 29),Z5540,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6634,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3317,(R Z7501 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z996 20),(R Z4922 u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1829,Z5698,Z1829,Z1829⟩,⟨(R u113 Z2558 113),Z6832,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3551,Z7599,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,Z7741,(R u65 Z118 65)⟩,⟨(R u20 Z1219 20),(R Z5217 u79 79),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2133,Z5998,Z2133,Z2133⟩,⟨Z2841,Z7122,Z2841,Z2841⟩⟩,⟨⟨Z488,(R Z4248 u79 79),Z488,Z488⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5438,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2246,Z6406,Z2246,Z2246⟩,⟨(R Z3049 u124 124),Z7307,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4538,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5590 u103 103),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6743,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3361,Z7519,Z3361,Z3361⟩⟩,⟨⟨Z1042,Z4959,Z1042,Z1042⟩,⟨(R u109 Z1917 109),(R Z5725 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),Z6856,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3594,(R Z7638 u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R Z7664 u88 88),(R u65 Z22 65)⟩,⟨Z1120,Z4991,Z1120,Z1120⟩,⟨Z1966,(R Z5768 u100 100),Z1966,Z1966⟩,⟨(R Z2731 u125 125),Z6956,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z244,Z4064,Z7777,Z244⟩,⟨Z1345,(R Z5253 u79 79),Z1345,Z1345⟩,⟨Z2176,Z6114,Z2176,Z2176⟩,⟨Z2867,Z7165,Z2867,Z2867⟩⟩,⟨⟨Z536,Z4364,Z536,Z536⟩,⟨(R u93 Z1486 93),Z5475,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6494,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u60 Z3072 60),Z7354,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z900,Z4599,Z900,Z900⟩,⟨(R Z1759 u100 100),(R Z5628 u103 103),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2509 113),Z6796,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,Z7546,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,Z7692,(R u1 Z40 1)⟩,⟨Z1152,(R Z5017 u100 100),Z1152,Z1152⟩,⟨Z1998,Z5807,Z1998,Z1998⟩,⟨Z2772,Z7009,Z2772,Z2772⟩⟩,⟨⟨(R Z323 u8 8),Z4114,Z7808,(R Z323 u8 8)⟩,⟨Z1382,(R (R Z5275 u79 79) u100 100),Z1382,Z1382⟩,⟨Z2204,Z6202,Z2204,Z2204⟩,⟨(R Z2942 u125 125),(R Z7232 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z569,(R Z4439 u103 103),Z569,Z569⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5516,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2322 109),Z6570,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7386,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z980,Z4667,Z980,Z980⟩,⟨(R Z1815 u100 100),Z5658,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2529 49),(R Z6818 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,Z7578,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,Z7719,(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),Z5042,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2070,Z5855,Z2070,Z2070⟩,⟨(R Z2809 u63 63),Z7088,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4227 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z5299 u79 79),Z1413,Z1413⟩,⟨Z2229,(R Z6354 u88 88),Z2229,Z2229⟩,⟨(R Z2994 u124 124),Z7259,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z601,Z4520,Z601,Z601⟩,⟨(R u93 Z1581 93),(R Z5559 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),Z6666,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3321,(R Z7505 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4927 u79 79) u100 100),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1833,(R (R Z5709 u100 100) u103 103),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6840,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3568,Z7607,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,Z7746,(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R Z5226 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2151,Z6022,Z2151,Z2151⟩,⟨(R u64 Z2845 64),Z7130,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z500,Z4326,Z500,Z500⟩,⟨Z1442,(R Z5444 u100 100),Z1442,Z1442⟩,⟨Z2251,Z6422,Z2251,Z2251⟩,⟨(R u60 Z3056 60),Z7311,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4547,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5600 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u64 (R u16 Z2454 16) 64),Z6753,(R u64 (R u16 Z2454 16) 64),(R u64 (R u16 Z2454 16) 64)⟩,⟨Z3382,Z7525,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1077 93),Z4964,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R Z5730 u103 103),Z1936,Z1936⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6861,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3620,(R Z7645 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R Z7670 u88 88),(R u65 Z26 65)⟩,⟨Z1139,Z5003,Z1139,Z1139⟩,⟨Z1972,(R Z5774 u100 100),Z1972,Z1972⟩,⟨Z2749,(R Z6975 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z276 72),Z4080,Z7783,(R u72 Z276 72)⟩,⟨Z1351,(R (R Z5260 u79 79) u103 103),Z1351,Z1351⟩,⟨Z2180,Z6130,Z2180,Z2180⟩,⟨(R Z2887 u128 128),Z7181,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z546,Z4380,Z546,Z546⟩,⟨(R u93 Z1491 93),(R Z5483 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z6511,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7362,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z928,Z4616,Z928,Z928⟩,⟨Z1763,Z5636,Z1763,Z1763⟩,⟨(R u113 Z2513 113),Z6800,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,Z7550,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z7698,(R u65 Z62 65)⟩,⟨Z1164,Z5023,Z1164,Z1164⟩,⟨Z2003,(R Z5823 u103 103),Z2003,Z2003⟩,⟨Z2776,Z7017,Z2776,Z2776⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4195 u79 79),Z7819,(R (R Z352 u79 79) u103 103)⟩,⟨Z1392,(R Z5280 u79 79),Z1392,Z1392⟩,⟨Z2211,Z6218,Z2211,Z2211⟩,⟨(R u60 Z2959 60),Z7239,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z574,Z4451,Z574,Z574⟩,⟨(R u93 Z1528 93),Z5526,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6579,Z2329,Z2329⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7490,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z986 u84 84),Z4694,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,(R Z5667 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R Z6822 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3533,Z7589,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,Z7727,(R u1 Z100 1)⟩,⟨(R u20 Z1202 20),Z5052,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨Z2817,Z7092,Z2817,Z2817⟩⟩,⟨⟨Z459,(R Z4234 u79 79),Z459,Z459⟩,⟨(R u20 Z1418 20),(R Z5308 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2237,Z6366,Z2237,Z2237⟩,⟨Z2999,Z7267,Z2999,Z2999⟩⟩,⟨⟨Z611,Z4526,Z611,Z611⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5568,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2382,Z6691,Z2382,Z2382⟩,⟨Z3328,(R Z7509 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4931 u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1837,(R Z5713 u100 100),Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6845,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3574,Z7615,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3866,Z7751,(R u20 Z161 20)⟩,⟨(R u93 Z1293 93),(R Z5233 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,Z6050,Z2159,Z2159⟩,⟨Z2850,Z7137,Z2850,Z2850⟩⟩,⟨⟨(R Z508 u78 78),Z4334,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1462 u124 124),(R Z5456 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2256 60),Z6434,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3060 60),Z7316,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4559 u100 100) u103 103),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5604,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2482 u128 128),Z6758,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3388,Z7532,Z3388,Z3388⟩⟩,⟨⟨Z1095,Z4974,Z1095,Z1095⟩,⟨Z1945,Z5736,Z1945,Z1945⟩,⟨(R (R Z2676 u84 84) u124 124),Z6870,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3641,(R Z7649 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7675 u88 88),(R u65 Z30 65)⟩,⟨(R Z1143 u88 88),Z5007,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,(R Z5781 u100 100),Z1976,Z1976⟩,⟨Z2757,Z6987,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z289 72),Z4088,Z7789,(R u72 Z289 72)⟩,⟨Z1357,(R Z5264 u79 79),Z1357,Z1357⟩,⟨Z2185,Z6150,Z2185,Z2185⟩,⟨(R (R Z2891 u88 88) u128 128),Z7202,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4390 u103 103),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5492,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6535,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3202,Z7370,Z3202,Z3202⟩⟩,⟨⟨(R Z933 u84 84),(R Z4632 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1783,Z5643,Z1783,Z1783⟩,⟨(R u113 Z2517 113),Z6807,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3472,Z7555,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,Z7705,(R u65 Z66 65)⟩,⟨Z1171,(R Z5029 u103 103),Z1171,Z1171⟩,⟨Z2033,(R Z5833 u103 103),Z2033,Z2033⟩,⟨Z2781,Z7039,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z392 72),(R Z4211 u79 79),Z7825,(R u72 Z392 72)⟩,⟨Z1401,(R (R Z5287 u79 79) u103 103),Z1401,Z1401⟩,⟨Z2215,Z6250,Z2215,Z2215⟩,⟨Z2978,Z7243,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z582 16),Z4462,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1535 93),(R Z5534 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),Z6606,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3279 64),Z7494,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u20 Z992 20),Z4703,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1825,Z5676,Z1825,Z1825⟩,⟨(R u113 Z2554 113),(R Z6826 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3540,Z7594,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,Z7735,(R u1 Z104 1)⟩,⟨(R u20 Z1208 20),(R (R Z5212 u79 79) u100 100),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u109 Z2115 109),(R Z5982 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2828 127),(R Z7107 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z475,(R Z4239 u79 79),Z475,Z475⟩,⟨(R u20 Z1424 20),Z5426,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2241,Z6382,Z2241,Z2241⟩,⟨(R u127 Z3038 127),Z7278,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z616 u80 80),Z4532,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u64 (R u16 Z1625 16) 64),Z5579,(R u64 (R u16 Z1625 16) 64),(R u64 (R u16 Z1625 16) 64)⟩,⟨(R u45 Z2395 45),Z6735,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,Z7514,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z1008 20),Z4955,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1871,Z5719,Z1871,Z1871⟩,⟨(R u113 Z2612 113),Z6850,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3579,(R Z7633 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3876,Z7759,(R (R Z191 u84 84) u100 100)⟩,⟨Z1328,(R Z5240 u79 79),Z1328,Z1328⟩,⟨Z2164,Z6066,Z2164,Z2164⟩,⟨(R u64 Z2854 64),Z7142,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z512,(R Z4340 u103 103),Z512,Z512⟩,⟨(R u29 Z1470 29),Z5462,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2262 60),(R Z6458 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7333 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4572 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5611 u100 100),Z1712,Z1712⟩,⟨(R (R Z2486 u80 80) u128 128),Z6770,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3422,Z7536,Z3422,Z3422⟩⟩,⟨⟨Z1107,(R Z4981 u100 100),Z1107,Z1107⟩,⟨Z1949,Z5743,Z1949,Z1949⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6926,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,⟨Z3647,(R Z7654 u88 88),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28918 ok28918)
