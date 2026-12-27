import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s38609 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089211) (lf 1071984265065775208) (lf 57349)) (node (lf 237595) (lf 954852741401444376) (lf 9076734940747651481668) (lf 237595)) (node (lf 2056383) (lf 9371648634557661675544) (lf 2056383) (lf 2056383)) (node (lf 1843401) (lf 116560312827956) (lf 1843401) (lf 1843401))) (node (node (lf 13745036271621) (lf 3391773) (lf 7674728314962298044424) (lf 13745036271621)) (node (lf 15503532199) (lf 1008913530189774888) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 6346436651858344083484) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 9371954913417183887446) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552966797) (lf 3539277) (lf 17181081620) (lf 112711552966797)) (node (lf 1958031) (lf 13422362691) (lf 1958031) (lf 1958031)) (node (lf 876619) (lf 9371720695450234617886) (lf 876619) (lf 876619)) (node (lf 7986864231) (lf 1130517865209397262) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516339626131) (lf 3342711) (lf 129755526299716) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 6641539514444890226704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912656949392) (lf 9371909852132142661672) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852679219) (lf 2097403) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1335435) (lf 140204310388959) (lf 78074452492296) (lf 1335435)) (node (lf 990878240020267148) (lf 878307490923020316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 6715389545532692463640) (lf 4094009373) (lf 4094009373)) (node (lf 1810587) (lf 7822338321638029361206) (lf 1810587) (lf 1810587))) (node (node (lf 84122371432581) (lf 3211559) (lf 81373255860236) (lf 84122371432581)) (node (lf 10920940896786378424328) (lf 900818892459933748) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7822338331541218279556) (lf 6715425576528734748700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 10402988040) (lf 942183) (lf 942183))) (node (node (lf 9731956871) (lf 3359067) (lf 108861718052886) (lf 9731956871)) (node (lf 105564660367504) (lf 963886879429279828) (lf 105564660367504) (lf 105564660367504)) (node (lf 114912724082885) (lf 109961766567966) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 1130531059751780372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957885309060) (lf 3539327) (lf 130857453863016) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 6641602564839673528336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 8264961094718503436332) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 936839987327189019) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 8559964864919107715080) (lf 9463472261)) (node (lf 1335331) (lf 810734798842003486) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 8264961083723387158552) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 7896125303430559924288) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3424567) (lf 82472901722126) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 900819985864613942) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575395639430) (lf 7896071240443822080028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 1130534357481406472) (lf 1925315) (lf 1925315))) (node (node (lf 9731956877) (lf 3228003) (lf 1153035863883120662) (lf 9731956877)) (node (lf 64325255864341) (lf 1144031961552699459) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436432399) (lf 7379508369780556333096) (lf 5436432399) (lf 5436432399)) (node (lf 7315742795) (lf 1130534358420930582) (lf 7315742795) (lf 7315742795))) (node (node (lf 100615985488019) (lf 878307490117713936) (lf 8707691955289546227748) (lf 100615985488019)) (node (lf 101717107974297) (lf 7822239221555506102288) (lf 101717107974297) (lf 101717107974297)) (node (lf 47834326425623) (lf 9371864818334892130348) (lf 47834326425623) (lf 47834326425623)) (node (lf 13798732086116386258998) (lf 1044936279022436408) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 2617368583) (lf 3244301) (lf 8707601867903835865096) (lf 2617368583)) (node (lf 125906229469349) (lf 10940039198) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223011896) (lf 9371864807339775852568) (lf 175926223011896) (lf 175926223011896)) (node (lf 8523620447) (lf 117661166649416) (lf 8523620447) (lf 8523620447))) (node (node (lf 42334217805837) (lf 3195205) (lf 9076734911060837531662) (lf 42334217805837)) (node (lf 11068532865973856010252) (lf 900825483422752832) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027399367) (lf 139648446742556) (lf 14027399367) (lf 14027399367)) (node (lf 15906709733) (lf 1130531059214909452) (lf 15906709733) (lf 15906709733))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 127554489745446) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 7084234350616960499728) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 9371810772940340330536) (lf 5436448841) (lf 5436448841)) (node (lf 130307900154029) (lf 13959299099) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759301641) (lf 734172511369134104) (lf 1153029269094957112) (lf 31337759301641)) (node (lf 499755) (lf 112159850332176) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 100067638165556) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001717) (lf 1044943975603830854) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 548883) (lf 7852630077) (lf 140754334580840) (lf 548883)) (node (lf 1286299) (lf 1008895936929988632) (lf 8707800060372300988486) (lf 1286299)) (node (lf 1400987) (lf 7379409281792660979736) (lf 1400987) (lf 1400987)) (node (lf 1008923978503880856) (lf 9371909858729212428340) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 40134926016521) (lf 3522845) (lf 1153029265873731592) (lf 40134926016521)) (node (lf 1384489) (lf 810742495423397932) (lf 1384489) (lf 1384489)) (node (lf 97926681115943860034904130) (lf 7895963154052764991516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556818512) (lf 137998775836694) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 7527046286980976582794) (lf 3342675) (lf 1153029266679037972) (lf 7527046286980976582794)) (node (lf 16040386703) (lf 954875276826345539) (lf 16040386703) (lf 16040386703)) (node (lf 1679437) (lf 7084369466302363254814) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 1071941932995690510) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339658901) (lf 3375485) (lf 127556637229126) (lf 99516339658901)) (node (lf 101717107957927) (lf 7526983229984559317008) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 6715425585324827770924) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1130504672546062372) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 7158066364012550996100) (lf 9408965512754617893054) (lf 7231790284410349322248) (lf 7158066364012550996100)) (node (lf 1302559) (lf 918820090991370268) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 7895981166252251250712) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 9371864823832450269238) (lf 1826971) (lf 1826971))) (node (node (lf 92919001391241) (lf 3457321) (lf 91268860657676) (lf 92919001391241)) (node (lf 12416524455) (lf 954862087988478004) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 7896017197248293535772) (lf 1630279) (lf 1630279)) (node (lf 942147) (lf 1130494775062216712) (lf 942147) (lf 942147))) (node (node (lf 711647915559436422) (lf 3490139) (lf 135249997512726) (lf 711647915559436422)) (node (lf 7717969971) (lf 1008922877850550356) (lf 7717969971) (lf 7717969971)) (node (lf 121510062301381) (lf 116558836432926) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 1130538756333289492) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 30238650343447) (lf 684626312694005776) (lf 135255768875116) (lf 30238650343447)) (node (lf 31339772813337) (lf 8264916043329066860560) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544200348022960848916) (lf 7822284272944942678060) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 134705544077493) (lf 1130531060959739942) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 107761266884616) (lf 10000375941)) (node (lf 417827) (lf 900806791725080606) (lf 417827) (lf 417827)) (node (lf 1564855) (lf 7822284261949826400280) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 7896161332227578953792) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3359035) (lf 108861181181966) (lf 1155085)) (node (lf 11611234443) (lf 963870386754863158) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 8265042150715703230492) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 1130481581190922252) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697043081) (lf 3178857) (lf 107763145932836) (lf 114908697043081)) (node (lf 101716973740197) (lf 15033983072) (lf 101716973740197) (lf 101716973740197)) (node (lf 7449747471) (lf 98967321215016) (lf 7449747471) (lf 7449747471)) (node (lf 16040960235) (lf 11007123492) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 954842291477438480) (lf 9003074047650059616292) (lf 118208171532423)) (node (lf 101717107875993) (lf 7379562399781945344016) (lf 101717107875993) (lf 101717107875993)) (node (lf 12617996332616565440534) (lf 9371900847131911159852) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880279) (lf 1130537659237564472) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9597689991) (lf 3440913) (lf 8560036922513145774088) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 1144001175226966046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17248559293) (lf 8265105198911463276568) (lf 17248559293) (lf 17248559293)) (node (lf 6376054815) (lf 8265096220299510841420) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787531) (lf 3342661) (lf 7305586274501646270484) (lf 112709673787531)) (node (lf 15906218149) (lf 954868685058244672) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147913) (lf 7822176178857304195102) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 1130538755796418572) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190509587) (lf 3539315) (lf 17181229094) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 83572547584016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436416017) (lf 8265042157312772997160) (lf 5436416017) (lf 5436416017)) (node (lf 1067481769849749676) (lf 16846225512) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1261038683667218452) (lf 774708756306296856) (lf 8560226100085774745656) (lf 1261038683667218452)) (node (lf 516123) (lf 9371900831738748370960) (lf 516123) (lf 516123)) (node (lf 1761493) (lf 7896071253637961613364) (lf 1761493) (lf 1761493)) (node (lf 17249001657) (lf 1130537660177088582) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 1130537662861443182) (lf 1204357)) (node (lf 1286173) (lf 10201096216) (lf 9003074071839315427408) (lf 1286173)) (node (lf 1548349) (lf 6641584554839210524696) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 7527136373262611120182) (lf 778323) (lf 778323))) (node (node (lf 79791760605869319544422404) (lf 3473695) (lf 9076689871766028861448) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 954857684640227372) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747322053) (lf 6641602571436743295004) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490641) (lf 138004547862555) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 17043571204107) (lf 3473749) (lf 8707800032884510294036) (lf 17043571204107)) (node (lf 1417361) (lf 1008918477656555596) (lf 1417361) (lf 1417361)) (node (lf 59928820162629) (lf 8264961087021922041886) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 1130485979774369812) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670533) (lf 3473789) (lf 135253218738246) (lf 117108525670533)) (node (lf 100617327796375) (lf 6641584550441164013584) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839151123) (lf 7822230229749414133804) (lf 5839151123) (lf 5839151123)) (node (lf 2007157) (lf 1130533259848810532) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 17248821441) (lf 8781316786604770230280) (lf 2483101701)) (node (lf 10551960982613777399830) (lf 963877533110681628) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 6715425574329711493144) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 8265105215404137693238) (lf 2056395) (lf 2056395))) (node (node (lf 7379382255801213173892) (lf 3457325) (lf 127552744914956) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 1008905279020490804) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839052807) (lf 7527091322972686172188) (lf 5839052807) (lf 5839052807)) (node (lf 1990885) (lf 891797947497889800) (lf 1990885) (lf 1990885))) (node (node (lf 44531361898505) (lf 3408225) (lf 7674674279463350894614) (lf 44531361898505)) (node (lf 16308936883) (lf 1144030864524427348) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 123155906297886) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257865) (lf 16845553686) (lf 15638257865) (lf 15638257865))) (node (node (lf 84023517546404981246148614) (lf 734173610343907344) (lf 135256305746036) (lf 84023517546404981246148614)) (node (lf 35737953542185) (lf 7084360451406527102992) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832804037) (lf 9371810775139363586092) (lf 14832804037) (lf 14832804037)) (node (lf 69826975260727) (lf 1130538757541249062) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 129751499767816) (lf 13221666949)) (node (lf 1466531) (lf 954852741804097566) (lf 1466531) (lf 1466531)) (node (lf 2089151) (lf 7822320290746845429784) (lf 2089151) (lf 2089151)) (node (lf 15101304989) (lf 8265105220901695832128) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143932939) (lf 3375425) (lf 130851414065166) (lf 42333143932939)) (node (lf 1417261) (lf 1008906378532118582) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 7896161312436369653788) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 16845471756) (lf 7047258181) (lf 7047258181))) (node (node (lf 1204243) (lf 3309929) (lf 129753378816036) (lf 1204243)) (node (lf 134702322573477) (lf 17046986878) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449665551) (lf 7822239234749645635624) (lf 7449665551) (lf 7449665551)) (node (lf 7315742797) (lf 12349300792) (lf 7315742797) (lf 7315742797))) (node (node (lf 7895918115861830975622) (lf 1008885487811190800) (lf 1153022670817132582) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 9371810759746200797200) (lf 12953526453) (lf 12953526453)) (node (lf 14430134471) (lf 123156845821996) (lf 14430134471) (lf 14430134471)) (node (lf 17114783927) (lf 1130517868833275972) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 7305739390291907379208) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 864783498371137576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 9371954879332323426328) (lf 565315) (lf 565315)) (node (lf 15101321431) (lf 117661435084876) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720901) (lf 3375433) (lf 101165002326036) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 12885450816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 9371702681051725103134) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 16845488142) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801155093) (lf 3277173) (lf 127555697705016) (lf 46732801155093)) (node (lf 31339772796967) (lf 6641530507245635469328) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395921) (lf 7896125290236420390952) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 16846274670) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 819744752580083736) (lf 8707908139066776682552) (lf 10268893333)) (node (lf 1564861) (lf 139647641436176) (lf 1564861) (lf 1564861)) (node (lf 15101255833) (lf 7896107282434980642868) (lf 15101255833) (lf 15101255833)) (node (lf 2105589) (lf 1044949473161969744) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 1204359) (lf 1720444884563509310) (lf 140754334679156) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 711654507528044572) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532541) (lf 7527028270378879615000) (lf 532541) (lf 532541)) (node (lf 1827037) (lf 9371810780636921724982) (lf 1827037) (lf 1827037))) (node (node (lf 110510650499207) (lf 3195173) (lf 1153035862943596552) (lf 110510650499207)) (node (lf 57728185999397) (lf 11544059948) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377247941) (lf 7822194192156302082076) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821457) (lf 698136016694919176) (lf 17248821457) (lf 17248821457))) (node (node (lf 2080497671) (lf 3408215) (lf 1153056754470141972) (lf 2080497671)) (node (lf 12953428137) (lf 13690830915) (lf 12953428137) (lf 12953428137)) (node (lf 100344827939109294114947140) (lf 7896071241543333707806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1130494775867523092) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 134154378182736) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 7822176171160722800656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916691) (lf 7084369473998944649260) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 828753601303609382) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 6124994647185017716744) (lf 4630618117)) (node (lf 999886538786652302) (lf 10469531676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 98966247473176) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 139650191573046) (lf 6510321749) (lf 6510321749))) (node (node (lf 7379454317793767399556) (lf 3424565) (lf 17181016076) (lf 7379454317793767399556)) (node (lf 128105521160357) (lf 12080144436) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789314) (lf 100066027552796) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990887) (lf 1044920334828765192) (lf 1990887) (lf 1990887))) (node (node (lf 1225023080250851340) (lf 3514795) (lf 8560172038198548529174) (lf 1225023080250851340)) (node (lf 1482805) (lf 14362001443) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 94569274638376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638012073) (lf 1130512368188047382) (lf 15638012073) (lf 15638012073))) (node (node (lf 100615985504407) (lf 810737552788455440) (lf 8560036937906308562980) (lf 100615985504407)) (node (lf 11511056563710617616424) (lf 9371756716550672252944) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 134704470204565) (lf 109962706092076) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 1130512370469748792) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1543577607) (lf 3293449) (lf 17180983304) (lf 1543577607)) (node (lf 88255274414891845003001860) (lf 963877533244899358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 9371846792941266337816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1008927826794610844) (lf 139650862661696) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 42333143965709) (lf 3506497) (lf 7674593210272011567118) (lf 42333143965709)) (node (lf 11068316684945203691532) (lf 12214362166) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12101424440460528091144) (lf 8265105201110486532124) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315693605) (lf 882790748511567884) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3244397) (lf 101166210285606) (lf 12013707411)) (node (lf 101716973625493) (lf 6198790635077291409424) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407054862) (lf 9371765736944066543656) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7315693613) (lf 16845930564) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026205551422750854) (lf 9664225296) (lf 1153049059096592422) (lf 7896026205551422750854)) (node (lf 12953526425) (lf 109960827043856) (lf 12953526425) (lf 12953526425)) (node (lf 16577650887) (lf 7527091336166825705524) (lf 16577650887) (lf 16577650887)) (node (lf 140204310421687) (lf 1130537660042870852) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355901063) (lf 3408153) (lf 9002839845076273135624) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 918826693899681832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 7822131141761518780444) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 117661971955796) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479126669) (lf 3391821) (lf 127553281785876) (lf 112710479126669)) (node (lf 1564839) (lf 954873077803057219) (lf 1564839) (lf 1564839)) (node (lf 15638012041) (lf 7822194193255813709854) (lf 15638012041) (lf 15638012041)) (node (lf 7449944167) (lf 828747553117241358) (lf 7449944167) (lf 7449944167))) (node (node (lf 83418980840614172431630340) (lf 3211639) (lf 17181376568) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 7822122127965194256400) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556881) (lf 8265096200508301541416) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718443) (lf 16509747227) (lf 17114718443) (lf 17114718443))) (node (node (lf 10268876937) (lf 900803493190197272) (lf 9076689904751377694788) (lf 10268876937)) (node (lf 2056381) (lf 7084252369413516525592) (lf 2056381) (lf 2056381)) (node (lf 1843413) (lf 7896125296833490157620) (lf 1843413) (lf 1843413)) (node (lf 17248886969) (lf 1130537660848177232) (lf 17248886969) (lf 17248886969)))))) (node (node (node (node (node (lf 155653) (lf 2056435) (lf 1130534363923857512) (lf 155653)) (node (lf 253979) (lf 954846689523949592) (lf 1153035866970128452) (lf 253979)) (node (lf 1466539) (lf 6346391613663047041048) (lf 1466539) (lf 1466539)) (node (lf 15101141145) (lf 9371900851529957670964) (lf 15101141145) (lf 15101141145))) (node (node (lf 40134925950981) (lf 3440925) (lf 8560172030501967134728) (lf 40134925950981)) (node (lf 12282290311) (lf 11274616867) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 6641584557038233780252) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 139652339056726) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 6346382602072256233604) (lf 3359055) (lf 9002758786880050085908) (lf 6346382602072256233604)) (node (lf 11476983951) (lf 13423370312) (lf 11476983951) (lf 11476983951)) (node (lf 15772262603) (lf 7527082316872943042590) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 1044920335231418382) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108525670547) (lf 3449251) (lf 135253084520516) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 6715326490739862650896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734800) (lf 123156577386536) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986896979) (lf 747687708499165220) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1597579) (lf 9445881521099734106302) (lf 5534689829625983565832) (lf 1597579)) (node (lf 990895282651873428) (lf 900805692213452828) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499757) (lf 7084324427007554584600) (lf 499757) (lf 499757)) (node (lf 1827027) (lf 7896125297933001785398) (lf 1827027) (lf 1827027))) (node (node (lf 110510650499205) (lf 3260711) (lf 6789068428839538032652) (lf 110510650499205)) (node (lf 11342766245) (lf 900818886352986164) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 7084360458003596869660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843843) (lf 16845438984) (lf 843843) (lf 843843))) (node (node (lf 10671497359) (lf 3391835) (lf 114359276273686) (lf 10671497359)) (node (lf 1466419) (lf 963886874261880899) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 7822338308443889827870) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 1130533258775068692) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 116559171977283) (lf 135255500439656) (lf 1237015)) (node (lf 1515577) (lf 6715389541134645952528) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 100067101294636) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 1130517866820010022) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 90169080578056) (lf 10000343173)) (node (lf 303139) (lf 819744752982736926) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 100065759117336) (lf 1581247) (lf 1581247)) (node (lf 761941) (lf 8265060184905422045248) (lf 761941) (lf 761941))) (node (node (lf 11476770955) (lf 3178809) (lf 90169483231246) (lf 11476770955)) (node (lf 1400875) (lf 918834384642531382) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8265006121918684200988) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 1130537656016338952) (lf 1925283) (lf 1925283))) (node (node (lf 9731956873) (lf 3260771) (lf 8707908120375079010326) (lf 9731956873)) (node (lf 64324987297813) (lf 15033172003) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376005703) (lf 7527082322370501181480) (lf 6376005703) (lf 6376005703)) (node (lf 7315742763) (lf 1130538756467507222) (lf 7315742763) (lf 7315742763))) (node (node (lf 118208171532435) (lf 918813493921603600) (lf 1153022670682914852) (lf 118208171532435)) (node (lf 12416639157) (lf 8264961079325340647440) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 7896161321232462676012) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798700558169410289718) (lf 1130531062167699512) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2617434119) (lf 3260685) (lf 1153011673687425032) (lf 2617434119)) (node (lf 99517413499013) (lf 10603749406) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 8265096191712208519192) (lf 12953575609) (lf 12953575609)) (node (lf 6510338079) (lf 123158724870216) (lf 6510338079) (lf 6510338079))) (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 1153035863346249742) (lf 81000834017446539126980612)) (node (lf 11611234469) (lf 900827140743299136) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 6715371534432717832222) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 1130533258238197772) (lf 16443580645) (lf 16443580645))) (node (node (lf 1220629) (lf 3244399) (lf 129753513033766) (lf 1220629)) (node (lf 6936804533563976614036) (lf 7379382255796850196496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 7527172394363048755240) (lf 6510223437) (lf 6510223437)) (node (lf 130307497500845) (lf 13959913552) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759285257) (lf 702645109250031640) (lf 7674737348549831868472) (lf 31337759285257)) (node (lf 499739) (lf 9371864802941729341456) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 9371765743541136310324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 1130531063107223622) (lf 2023669) (lf 2023669))))) (node (node (node (node (lf 77978150488493595035746308) (lf 208914994659388) (lf 1130534364192292972) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 1008913529116033048) (lf 9076734941847163109446) (lf 1302683)) (node (lf 2056363) (lf 7526983234382605828120) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 123157382692916) (lf 778333) (lf 778333))) (node (node (lf 40134926082057) (lf 3359007) (lf 7674737322161552801800) (lf 40134926082057)) (node (lf 31338833174565) (lf 819749701120606252) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8264898035527627112476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556802128) (lf 2056219) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7527046286980775231620) (lf 3375445) (lf 7674737328758622568468) (lf 7527046286980775231620)) (node (lf 1071961176328683662) (lf 954875284275494988) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535388921925) (lf 7379517371482252951582) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 1130534357884059662) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525703317) (lf 3391869) (lf 129755660517446) (lf 117108525703317)) (node (lf 101717107859607) (lf 7822131135164449013776) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 7084360466799689891884) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 891802896575283236) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1089541) (lf 17249067233) (lf 7305577260705321746440) (lf 1089541)) (node (lf 34636696838159) (lf 954852741669879836) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559197) (lf 8264916047727113371672) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 7896161326730020814902) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3244331) (lf 101164465455116) (lf 110511187435657)) (node (lf 11342766217) (lf 954862082686738484) (lf 11342766217) (lf 11342766217)) (node (lf 5839069255) (lf 8264952078723155656732) (lf 5839069255) (lf 5839069255)) (node (lf 106994141370981130044981282) (lf 828747552714588168) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1187857) (lf 3539291) (lf 17181098006) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 14228414548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323589) (lf 8265105202209998159902) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282128667113555558440) (lf 140754333892628) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830836387863) (lf 878285499884830736) (lf 17181802604) (lf 47830836387863)) (node (lf 35737953558569) (lf 94567664025616) (lf 35737953558569) (lf 35737953558569)) (node (lf 12544308438262509879316) (lf 7896071249239915102252) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1103514964915290292) (lf 1130533259983028262) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 108860778528776) (lf 11074117765)) (node (lf 1351843) (lf 900827138461597726) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 7896071238244798824472) (lf 12819292319) (lf 12819292319)) (node (lf 761885) (lf 8265096213702441074752) (lf 761885) (lf 761885))) (node (node (lf 15944059559947) (lf 3391803) (lf 114358739402766) (lf 15944059559947)) (node (lf 15772000427) (lf 963870381587324982) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 109961632350236) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 1130484879725854732) (lf 1876069) (lf 1876069))) (node (node (lf 14026940557) (lf 3211625) (lf 108862657576996) (lf 14026940557)) (node (lf 101716973740181) (lf 1144037461594194016) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449698375) (lf 7084369471799921393704) (lf 7449698375) (lf 7449698375)) (node (lf 16040943819) (lf 16845668388) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782210711) (lf 963859940119330832) (lf 1153051257985663012) (lf 118209782210711)) (node (lf 12416639145) (lf 7527136352371890192400) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856248672278) (lf 8265105209906579554348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 1130538758749208632) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 8707610875103090622472) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 774711497837576227) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559289) (lf 117657945423896) (lf 17248559289) (lf 17248559289)) (node (lf 1040479) (lf 116561923440716) (lf 1040479) (lf 1040479))) (node (node (lf 95118293049483) (lf 3162439) (lf 7674521155976508391444) (lf 95118293049483)) (node (lf 15906218125) (lf 954868679756505152) (lf 15906218125) (lf 15906218125)) (node (lf 14027399365) (lf 7895963155152276619294) (lf 14027399365) (lf 14027399365)) (node (lf 15906676933) (lf 140754333827084) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944596496389) (lf 3178869) (lf 107764488110136) (lf 15944596496389)) (node (lf 9002857884217955877012) (lf 9371630615761105649680) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223377) (lf 109962437656616) (lf 6510223377) (lf 6510223377)) (node (lf 130307833036972) (lf 15838576667) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1261038683667218440) (lf 774702703288090648) (lf 8707800052675719594040) (lf 1261038683667218440)) (node (lf 417835) (lf 117657408552976) (lf 417835) (lf 417835)) (node (lf 14430150809) (lf 8265006135112823734324) (lf 14430150809) (lf 14430150809)) (node (lf 2023657) (lf 1130538759688732742) (lf 2023657) (lf 2023657))))) (node (node (node (node (lf 1335429) (lf 69826975227999) (lf 1130538762373087342) (lf 1335429)) (node (lf 10478020865789331144716) (lf 13087473688) (lf 1153051260938453072) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 6715371531134182948888) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 7822284278442500816950) (lf 778315) (lf 778315))) (node (node (lf 79791760605869320014209030) (lf 3490079) (lf 1153030365385375752) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 963864889196724268) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840344261) (lf 6715389547731715719196) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 138005084799003) (lf 15101305041) (lf 15101305041))) (node (node (lf 17043571204103) (lf 3490133) (lf 8707908119275567382548) (lf 17043571204103)) (node (lf 1581225) (lf 1008918473160097859) (lf 1581225) (lf 1581225)) (node (lf 44535388872717) (lf 100066161770526) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 9932333076) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 3506557) (lf 17181491270) (lf 117110136348821)) (node (lf 105015642742935) (lf 6715371526736136437776) (lf 105015642742935) (lf 105015642742935)) (node (lf 102158438002440724053245970) (lf 7896017206044386557996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679253) (lf 1071946881670430756) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4630585349) (lf 141304291655872) (lf 9076464691784659927048) (lf 4630585349)) (node (lf 10551960982613777399822) (lf 1008892084880957468) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 7084360455804573614104) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 117659958689846) (lf 1663131) (lf 1663131))) (node (node (lf 7379454313395251101828) (lf 3522861) (lf 129751768203276) (lf 7379454313395251101828)) (node (lf 12416524453) (lf 1008913530995081268) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 7822239228152575868956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 1130512367248523272) (lf 1876163) (lf 1876163))) (node (node (lf 44531361882121) (lf 3440993) (lf 1153022669743390742) (lf 44531361882121)) (node (lf 12282388627) (lf 1144030862041055299) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 139648580960286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257833) (lf 1130494776001740822) (lf 15638257833) (lf 15638257833))) (node (node (lf 87421443301523) (lf 711647910458277904) (lf 17181868148) (lf 87421443301523)) (node (lf 35737953542169) (lf 7379508356586416799760) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832803989) (lf 7822320301741961707564) (lf 14832803989) (lf 14832803989)) (node (lf 65428660084791) (lf 140754334040102) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 13221798021) (lf 3178761) (lf 130851011411976) (lf 13221798021)) (node (lf 1351717) (lf 954849988058832926) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 7896107267041817853976) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 117660629778496) (lf 14832804045) (lf 14832804045))) (node (node (lf 15944059559941) (lf 3408193) (lf 135249460641806) (lf 15944059559941)) (node (lf 59926403964965) (lf 1008913531129298998) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 8265096193911231774748) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 738675560435449868) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 3342697) (lf 134151425392676) (lf 1543675923)) (node (lf 134702322573461) (lf 17046683715) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879407054918) (lf 7896026211044618059816) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7315742765) (lf 16845832248) (lf 7315742765) (lf 7315742765))) (node (node (lf 7896026205551489900690) (lf 1008913528579162128) (lf 8707800042780114944038) (lf 7896026205551489900690)) (node (lf 12416622761) (lf 7527172381168909221904) (lf 12416622761) (lf 12416622761)) (node (lf 16577650899) (lf 9371954890327439704108) (lf 16577650899) (lf 16577650899)) (node (lf 16577781975) (lf 1130531062973005892) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208351879) (lf 3326229) (lf 7674674271766769500168) (lf 11208351879)) (node (lf 30239321546759) (lf 900812295390167080) (lf 30239321546759) (lf 30239321546759)) (node (lf 581699) (lf 139648178307096) (lf 581699) (lf 581699)) (node (lf 17114603743) (lf 123158993305676) (lf 17114603743) (lf 17114603743))) (node (node (lf 95117487743109) (lf 3424585) (lf 107762072190996) (lf 95117487743109)) (node (lf 1400999) (lf 13087801408) (lf 1400999) (lf 1400999)) (node (lf 15638077641) (lf 6641602572536254922782) (lf 15638077641) (lf 15638077641)) (node (lf 15369543845) (lf 738675560569667598) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004465157) (lf 3309941) (lf 129754720993336) (lf 29139004465157)) (node (lf 34638441930791) (lf 6715317483540607893520) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750363153) (lf 8265060171711282511912) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523735147) (lf 16375513115) (lf 8523735147) (lf 8523735147))) (node (node (lf 101715094462601) (lf 819738699561877528) (lf 1153049060304551992) (lf 101715094462601)) (node (lf 1548467) (lf 6198808653873847435288) (lf 1548467) (lf 1548467)) (node (lf 1761481) (lf 109963242962996) (lf 1761481) (lf 1761481)) (node (lf 2007273) (lf 1130531063778312272) (lf 2007273) (lf 2007273))))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 5460866824533992112136) (lf 1335431)) (node (lf 103914386137229) (lf 756694358065217564) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 8264898033328603856920) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 7527172402059630149686) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325703) (lf 3260709) (lf 8707908112678497615880) (lf 92919001325703)) (node (lf 57727112224777) (lf 13087637548) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747289221) (lf 7895981168451274506268) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942032) (lf 1130481580922486792) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 87420906365067) (lf 3424599) (lf 91269531746326) (lf 87420906365067)) (node (lf 11611218065) (lf 13691805772) (lf 11611218065) (lf 11611218065)) (node (lf 100344237589254090412032012) (lf 8265006123018195828766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 1130504671472320532) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309074) (lf 3408255) (lf 135253889826896) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 7895963147455695224848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309215443) (lf 7379517379178834346028) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 1130504672680280102) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 7231799291609604079624) (lf 2483200005)) (node (lf 999903581552459926) (lf 13087506460) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 7084369463003828371480) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 7527172407557188288576) (lf 6510321741) (lf 6510321741))) (node (node (lf 1006739467) (lf 3506485) (lf 1153035863212032012) (lf 1006739467)) (node (lf 128104447385737) (lf 13087703092) (lf 128104447385737) (lf 128104447385737)) (node (lf 963880284776317062) (lf 9371765730346996776988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892547) (lf 1130531058946473992) (lf 1892547) (lf 1892547))) (node (node (lf 1225023080250851336) (lf 3539297) (lf 7674737329858134196246) (lf 1225023080250851336)) (node (lf 64324987412501) (lf 14362001475) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854107422429315212) (lf 9371720700947792756776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1049465172316979368) (lf 1130517865746268182) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118208171548823) (lf 810727102260609040) (lf 8707610890496253411364) (lf 118208171548823)) (node (lf 11511025036863824265240) (lf 7084369458605781860368) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003002017000365523092) (lf 7822338316140471222316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 65427854778423) (lf 936849882931986459) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 6125057697579801018376) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 1008893184392585246) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 7822338305145354944536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 112163608428616) (lf 1826911) (lf 1826911))) (node (node (lf 42334217707533) (lf 3522881) (lf 7674674275065304383502) (lf 42334217707533)) (node (lf 11068532865973856059428) (lf 13087719478) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614661) (lf 117658213859356) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564549) (lf 1130511268005314572) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 3260781) (lf 107763280150566) (lf 14161191059)) (node (lf 134702591025317) (lf 6346364587667236257808) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879407022094) (lf 7896071247040891846696) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 59930162339885) (lf 13288128539) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1253401) (lf 13087408144) (lf 7305793459875714990136) (lf 1253401)) (node (lf 12416524441) (lf 9371846788543219826704) (lf 12416524441) (lf 12416524441)) (node (lf 14430036119) (lf 7822239241346715402292) (lf 14430036119) (lf 14430036119)) (node (lf 140204310323383) (lf 1130538759554515012) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13356032135) (lf 3424537) (lf 9076626821371245559816) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 918841537642201128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 8264852999531353325596) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 123159530176596) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049477) (lf 3440973) (lf 129752305074196) (lf 95118293049477)) (node (lf 1368207) (lf 963880277192015939) (lf 1368207) (lf 1368207)) (node (lf 8560226109437932765320) (lf 7895981169550786134046) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986815079) (lf 1130504671069667342) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321931657363) (lf 3252619) (lf 108864805060676) (lf 86321931657363)) (node (lf 65424633258007) (lf 85771570872336) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709085524113) (lf 116559507521576) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 16510050422) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 918823944382414872) (lf 1153030369411907652) (lf 12416393365)) (node (lf 1564851) (lf 7526974227183351070744) (lf 1564851) (lf 1564851)) (node (lf 15101239449) (lf 112162266251316) (lf 15101239449) (lf 15101239449)) (node (lf 2105529) (lf 1130538760359821392) (lf 2105529) (lf 2105529)))))) (node (node (node (node (node (lf 286725) (lf 2056427) (lf 1130537662458789992) (lf 286725)) (node (lf 221203) (lf 963859940656201752) (lf 8707908145663846449220) (lf 221203)) (node (lf 1466523) (lf 6641539518842936737816) (lf 1466523) (lf 1466523)) (node (lf 1843353) (lf 8265105214304626065460) (lf 1843353) (lf 1843353))) (node (node (lf 22541666230281) (lf 3473693) (lf 8707745983091911983112) (lf 22541666230281)) (node (lf 15503646887) (lf 11275624488) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 7527028272577902870556) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818524) (lf 139653010145376) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 7526974222789667537028) (lf 3408207) (lf 1153012774004375572) (lf 7526974222789667537028)) (node (lf 16040419495) (lf 1144024264971190339) (lf 16040419495) (lf 16040419495)) (node (lf 13758980235) (lf 7896017198347805163550) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1130531059349127182) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283283) (lf 3187075) (lf 17181474884) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 7084261372214724771856) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329702032) (lf 9371954888128416448552) (lf 123159329702032) (lf 123159329702032)) (node (lf 13651122103080490516530) (lf 1130494776941264932) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 1335443) (lf 9445881521099733975230) (lf 81372987424776) (lf 1335443)) (node (lf 990895282651873420) (lf 900827138327379996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499741) (lf 7527046284777389129752) (lf 499741) (lf 499741)) (node (lf 1827019) (lf 8265060179407863906358) (lf 1827019) (lf 1827019))) (node (node (lf 92919001325701) (lf 3309863) (lf 8559955859918876213260) (lf 92919001325701)) (node (lf 101716168335525) (lf 918833290969448500) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 7379508363183486566428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 738675560167014408) (lf 942187) (lf 942187))) (node (node (lf 10671480971) (lf 3440987) (lf 127553416003606) (lf 10671480971)) (node (lf 3691421747) (lf 1008922875703066708) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871749) (lf 7896125284738862252062) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621353597059760200) (lf 1130534358286712852) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 17044108140563) (lf 1597475) (lf 17181769832) (lf 17044108140563)) (node (lf 35737953558581) (lf 7379472327789397770256) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 9371765739143089799212) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 1044926379994693659) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 91268592222216) (lf 11074084997)) (node (lf 319523) (lf 819741998096760862) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 9371765728147973521432) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 112163071557696) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 3211577) (lf 91268994875406) (lf 13624254603)) (node (lf 10994736873683535806474) (lf 954863187500105782) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535120453701) (lf 105563585773596) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851))) (node (node (lf 14026940559) (lf 3309923) (lf 91270471270436) (lf 14026940559)) (node (lf 93089501971846011145191444) (lf 15033720928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747527) (lf 7822230227550390878248) (lf 7449747527) (lf 7449747527)) (node (lf 7449960523) (lf 140754333909014) (lf 7449960523) (lf 7449960523))) (node (node (lf 118209782145171) (lf 918841536031588368) (lf 8707908128071660404772) (lf 118209782145171)) (node (lf 106115288719513) (lf 100065222246416) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426780905495) (lf 8265096202707324796972) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086115580952630) (lf 1130533261190987832) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4764917767) (lf 3293453) (lf 6789149491433807593480) (lf 4764917767)) (node (lf 125906229502117) (lf 13087522846) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559295) (lf 116558433779736) (lf 17248559295) (lf 17248559295)) (node (lf 778327) (lf 139651399532616) (lf 778327) (lf 778327))) (node (node (lf 86321394720907) (lf 3260741) (lf 8707908115977032499214) (lf 86321394720907)) (node (lf 12684992677) (lf 918839888039215168) (lf 12684992677) (lf 12684992677)) (node (lf 15638012103) (lf 7084306415907579953182) (lf 15638012103) (lf 15638012103)) (node (lf 15638241477) (lf 1130534357749841932) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944596496403) (lf 3285391) (lf 130853024677926) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 7526956208386795044880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448785) (lf 7822320299542938452008) (lf 5436448785) (lf 5436448785)) (node (lf 130307833233612) (lf 16846028880) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10330428896601853558792) (lf 711652308504789016) (lf 8560181064089500958776) (lf 10330428896601853558792)) (node (lf 516147) (lf 8265096187314162008080) (lf 516147) (lf 516147)) (node (lf 15101255893) (lf 7379562419573154644020) (lf 15101255893) (lf 15101255893)) (node (lf 17249001705) (lf 1130533262130511942) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1106053) (lf 208914457788476) (lf 1130537662727225452) (lf 1106053)) (node (lf 1269907) (lf 10200834072) (lf 1153035867104346182) (lf 1269907)) (node (lf 2056347) (lf 8264852997332330070040) (lf 2056347) (lf 2056347)) (node (lf 761939) (lf 139650057355316) (lf 761939) (lf 761939))) (node (node (lf 79790579942186610048679940) (lf 3408159) (lf 8560181037701221892104) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 864785690951942188) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 92369446043676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 137999849668635) (lf 15101321425) (lf 15101321425))) (node (node (lf 7527046286980976582788) (lf 3391829) (lf 8560181044298291658772) (lf 7527046286980976582788)) (node (lf 1417385) (lf 963882481382768716) (lf 1417385) (lf 1417385)) (node (lf 44535388921869) (lf 7527091324072197799966) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 1130538755930636302) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190661) (lf 3416479) (lf 130855172161606) (lf 99516071190661)) (node (lf 135802102669479) (lf 86871082516496) (lf 135802102669479) (lf 135802102669479)) (node (lf 7718215763) (lf 7379508371979579588652) (lf 7718215763) (lf 7718215763)) (node (lf 16577880243) (lf 1130512369127571492) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 17249067201) (lf 7674512142180183867400) (lf 872488965)) (node (lf 10551816850382935736334) (lf 954870333855924252) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 94568200896536) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 116560447045686) (lf 2056403) (lf 2056403))) (node (node (lf 110512261243017) (lf 3326251) (lf 108861046964236) (lf 110512261243017)) (node (lf 15637749927) (lf 963869282075697204) (lf 15637749927) (lf 15637749927)) (node (lf 47833655336967) (lf 98966515908636) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892581) (lf 1130504670667014152) (lf 1892581) (lf 1892581))) (node (node (lf 9346855575561) (lf 3318163) (lf 7305658333195195957270) (lf 9346855575561)) (node (lf 12282405043) (lf 14227767363) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 117658348077086) (lf 114912724033677) (lf 114912724033677)) (node (lf 1621353597059530792) (lf 10066550806) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 47832447000599) (lf 734172510832263184) (lf 135255903092846) (lf 47832447000599)) (node (lf 35737953558553) (lf 9371720687753653223440) (lf 35737953558553) (lf 35737953558553)) (node (lf 14295916741) (lf 8265006130714777223212) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 1130534359494672422) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 114358336749576) (lf 13221601413)) (node (lf 1368227) (lf 918823944785068062) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 105563317338136) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 116561118134336) (lf 15101305045) (lf 15101305045))) (node (node (lf 42332338626571) (lf 3522875) (lf 127552879132686) (lf 42332338626571)) (node (lf 1400971) (lf 963877534855512118) (lf 1400971) (lf 1400971)) (node (lf 44535120453641) (lf 7822338307344378200092) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726437) (lf 1130485979237498892) (lf 7315726437) (lf 7315726437))) (node (node (lf 14026940553) (lf 3228009) (lf 114360215797796) (lf 14026940553)) (node (lf 134702591025331) (lf 1144037459110920259) (lf 134702591025331) (lf 134702591025331)) (node (lf 5033746447) (lf 7379517376979811090472) (lf 5033746447) (lf 5033746447)) (node (lf 9224444023324234301610) (lf 11141341222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782145159) (lf 963849490866397200) (lf 8560118003799113007142) (lf 118209782145159)) (node (lf 12416639129) (lf 7822284257551779889168) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856248573974) (lf 117659287601196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114783975) (lf 140754334187576) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208302727) (lf 3490065) (lf 1153012773199069192) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 774711505823563816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 9371909843336049639448) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778271) (lf 9371900864724097204300) (lf 778271) (lf 778271))) (node (node (lf 112710479093899) (lf 3211591) (lf 9002686729286012026900) (lf 112710479093899)) (node (lf 103915460010125) (lf 12885426211) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012101) (lf 8264898036627138740254) (lf 15638012101) (lf 15638012101)) (node (lf 15906676901) (lf 1130485979371716622) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 3195253) (lf 108863999754296) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 5829873768000938803216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 9371846801737359360040) (lf 53331750395977) (lf 53331750395977)) (node (lf 1067481769849749676) (lf 15838961772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1261038683667202056) (lf 810737553325326360) (lf 9076734934150581715000) (lf 1261038683667202056)) (node (lf 352283) (lf 123154966773776) (lf 352283) (lf 352283)) (node (lf 15101255881) (lf 105565196386356) (lf 15101255881) (lf 15101255881)) (node (lf 2023609) (lf 140754334302278) (lf 2023609) (lf 2023609))))) (node (node (node (node (lf 1597573) (lf 69826975227967) (lf 140754334629998) (lf 1597573)) (node (lf 10478164998020038606868) (lf 1144003925751349272) (lf 1153056758496673872) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 7084306412609045069848) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 8265006136212335362102) (lf 680011) (lf 680011))) (node (node (lf 79791760605869320014209028) (lf 3522847) (lf 8560226073697495678984) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 1008900880973979692) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 7084324429206577840156) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248821469) (lf 138005219033115) (lf 17248821469) (lf 17248821469))) (node (node (lf 2080514063) (lf 3539285) (lf 1153049057888632852) (lf 2080514063)) (node (lf 1384593) (lf 1008918479804039244) (lf 1384593) (lf 1384593)) (node (lf 59928820162573) (lf 9371765731446508404766) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 10403086356) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 3539325) (lf 127557308317776) (lf 117110136283269)) (node (lf 135801968320663) (lf 7379454313390888255504) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150867) (lf 98967589650476) (lf 14430150867) (lf 14430150867)) (node (lf 7852679221) (lf 1130534359360454692) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 1153002877594271752) (lf 1409392645)) (node (lf 86441664369572064459407374) (lf 1008913529384468508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 7379508360984463310872) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 9371909859828724056118) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379454317793297612932) (lf 3277107) (lf 134149814779916) (lf 7379454317793297612932)) (node (lf 11342749833) (lf 12080021539) (lf 11342749833) (lf 11342749833)) (node (lf 127008023060679) (lf 7896026204447548293148) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 936833943771676680) (lf 1876131) (lf 1876131))) (node (node (lf 1224988445433233416) (lf 3473761) (lf 7305793441184017317910) (lf 1224988445433233416)) (node (lf 16308953267) (lf 1008923970718318627) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 6715389554328785485864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638241481) (lf 1130504671606538262) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615582834835) (lf 878288798419763216) (lf 17181884534) (lf 100615582834835)) (node (lf 31339638497305) (lf 7822230214356251344912) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443416773) (lf 7896107278036934131756) (lf 16443416773) (lf 16443416773)) (node (lf 69826975162455) (lf 1130511270958104632) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1105927) (lf 3211529) (lf 134149546344456) (lf 1105927)) (node (lf 29140078370853) (lf 963859941058854942) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 8265042148516679974936) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 123158187999296) (lf 14832803997) (lf 14832803997))) (node (node (lf 24740152582149) (lf 3440961) (lf 17181032462) (lf 24740152582149)) (node (lf 59926403964941) (lf 12214255651) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 116558702215196) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 1130494775330652172) (lf 7852630117) (lf 7852630117))) (node (node (lf 3422724115) (lf 3178861) (lf 135250937036836) (lf 3422724115)) (node (lf 103916265447589) (lf 17047249022) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322848423588385046542) (lf 8264961092519480180776) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 59930564993069) (lf 13153894427) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7896026202252887867526) (lf 9663963152) (lf 1153035864956862502) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 7822320286348798918672) (lf 12416622745) (lf 12416622745)) (node (lf 14430134423) (lf 139649520484396) (lf 14430134423) (lf 14430134423)) (node (lf 16577781943) (lf 1130533261996294212) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 3162391) (lf 8560117987306438590472) (lf 13355835527)) (node (lf 10847144912192706764834) (lf 900812289283219496) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 614467) (lf 6346391615862070296604) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 139651667968076) (lf 15101321375) (lf 15101321375))) (node (node (lf 112709673787525) (lf 3457353) (lf 108861583835156) (lf 112709673787525)) (node (lf 1400975) (lf 918844288233209928) (lf 1400975) (lf 1400975)) (node (lf 14027399305) (lf 7379472335485979164702) (lf 14027399305) (lf 14027399305)) (node (lf 9003074085041038983332) (lf 1130493675953225742) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46731190509573) (lf 3342709) (lf 134152767569976) (lf 46731190509573)) (node (lf 31339772698647) (lf 7084252365015470014480) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085556937) (lf 112161460944936) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735143) (lf 16375832692) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268893321) (lf 864774695835664408) (lf 7674737355146901635140) (lf 10268893321)) (node (lf 1548459) (lf 6346382606463792283672) (lf 1548459) (lf 1548459)) (node (lf 1761433) (lf 9371846808334429126708) (lf 1761433) (lf 1761433)) (node (lf 2007225) (lf 1130533262801600592) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 1597575) (lf 141304358953199) (lf 76974940848136) (lf 1597575)) (node (lf 121506572181645) (lf 810737553593761820) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 92369177608216) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 7896107283534492270646) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370119) (lf 3309861) (lf 1153049057083326472) (lf 110511187370119)) (node (lf 57728185999369) (lf 1144008874291871788) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840311429) (lf 94568469331996) (lf 125907840311429) (lf 125907840311429)) (node (lf 843877) (lf 1130484879457419272) (lf 843877) (lf 843877))) (node (node (lf 9731956875) (lf 3473751) (lf 101165136543766) (lf 9731956875)) (node (lf 12953428113) (lf 1144026466477916236) (lf 12953428113) (lf 12953428113)) (node (lf 100344827939109294114947084) (lf 105563719991326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 1130512368053829652) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 17181573200) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 92368640737296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134419) (lf 7527091331768779194412) (lf 14430134419) (lf 14430134419)) (node (lf 13724904574675183108148) (lf 1130511269750145062) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 7305586267904576503816) (lf 4630683653)) (node (lf 999903581552459918) (lf 1144000075715338268) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 7527091320773662916632) (lf 8523341879) (lf 8523341879)) (node (lf 794717) (lf 109964048269376) (lf 794717) (lf 794717))) (node (node (lf 2885787659) (lf 3522869) (lf 8707908114877520871436) (lf 2885787659)) (node (lf 12416524425) (lf 864791188510081078) (lf 12416524425) (lf 12416524425)) (node (lf 1035937878814244998) (lf 7527136358968959959068) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892515) (lf 1130533257969762312) (lf 1892515) (lf 1892515))) (node (node (lf 1225023080250834952) (lf 3162467) (lf 8560226081394077073430) (lf 1225023080250834952)) (node (lf 31339638464533) (lf 14362894422) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 6715425583125804515368) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 1130531059885998102) (lf 1925227) (lf 1925227))) (node (node (lf 100615582834823) (lf 819744752043212816) (lf 1153012775078117412) (lf 100615582834823)) (node (lf 106115288719541) (lf 7379517363785671557136) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 7896125292435443646508) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 936849887965347896) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4764803079) (lf 3391755) (lf 6789140484234552836104) (lf 4764803079)) (node (lf 99517413531813) (lf 1008913529518686238) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028284) (lf 7896125281440327368728) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510338135) (lf 116561655005256) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957888517) (lf 3547567) (lf 1153022669206519822) (lf 24740957888517)) (node (lf 11068532857727317475340) (lf 1144014371850010678) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490512069) (lf 9371909845535072895004) (lf 13490512069) (lf 13490512069)) (node (lf 7852564517) (lf 1130512367516958732) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3309933) (lf 108862791794726) (lf 12013723795)) (node (lf 103915996881045) (lf 6641512492847125954576) (lf 103915996881045) (lf 103915996881045)) (node (lf 12322920488879004368910) (lf 8265006128515753967656) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7315497005) (lf 13288824902) (lf 7315497005) (lf 7315497005))) (node (node (lf 13745439023113) (lf 1144003925214478352) (lf 7674728341350577111096) (lf 13745439023113)) (node (lf 7084382990303170461848) (lf 7822338300747308433424) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 16577650839) (lf 7896026217641687826484) (lf 16577650839) (lf 16577650839)) (node (lf 140204310192311) (lf 140754334285892) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1122313) (lf 3490073) (lf 1153022668803866632) (lf 1122313)) (node (lf 12282306727) (lf 954855490918711336) (lf 12282306727) (lf 12282306727)) (node (lf 1663171) (lf 86871887822876) (lf 1663171) (lf 1663171)) (node (lf 1144037465621446814) (lf 139652204838996) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 112710479093893) (lf 3457357) (lf 134150351650836) (lf 112710479093893)) (node (lf 1958055) (lf 13422362659) (lf 1958055) (lf 1958055)) (node (lf 1663051) (lf 8264916051025648255006) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1130511268139532302) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190675) (lf 3277175) (lf 114362363281476) (lf 99516071190675)) (node (lf 65424633159703) (lf 9371648630159615164432) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 8265105207707556298792) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663206) (lf 16846340214) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 12416393353) (lf 918817891968114712) (lf 8560226106682844512324) (lf 12416393353)) (node (lf 1564843) (lf 8264843990133075312664) (lf 1564843) (lf 1564843)) (node (lf 1745097) (lf 9371864822732938641460) (lf 1745097) (lf 1745097)) (node (lf 1908921) (lf 140751447654427) (lf 1908921) (lf 1908921)))))) (node (node (node (node (node (lf 548875) (lf 7852630109) (lf 1130538761970434152) (lf 548875)) (node (lf 221195) (lf 963853888912908312) (lf 8560226107782356140102) (lf 221195)) (node (lf 2056371) (lf 7084261376612771282968) (lf 2056371) (lf 2056371)) (node (lf 1646745) (lf 117659824472116) (lf 1646745) (lf 1646745))) (node (node (lf 40133852274697) (lf 3490077) (lf 9076680864566774104072) (lf 40133852274697)) (node (lf 8486322021408760414342) (lf 13087604776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412128261) (lf 7822176177757792567324) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 137998641618964) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7527046280383705464964) (lf 3457359) (lf 7674674278363839266836) (lf 7527046280383705464964)) (node (lf 16040419471) (lf 954875282128011340) (lf 16040419471) (lf 16040419471)) (node (lf 1053954476615417994) (lf 98966650126366) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 1130533258372415502) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321931657349) (lf 3219847) (lf 114362497499206) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 7379409277394614468624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229187940496) (lf 139649252048936) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662547) (lf 828752501791981604) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597587) (lf 9445881521099197104318) (lf 6789068426640514777096) (lf 1597587)) (node (lf 8117414155484147122316) (lf 918823944650850332) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 7822194189957278826520) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 112162400469046) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370117) (lf 3326247) (lf 90169349013516) (lf 110511187370117)) (node (lf 92919941079177) (lf 918833285130903604) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 7822230220953321111580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876611) (lf 747682759421771784) (lf 876611) (lf 876611))) (node (node (lf 10671480967) (lf 3473755) (lf 129752439291926) (lf 10671480967)) (node (lf 7717953587) (lf 1008922871206674499) (lf 7717953587) (lf 7717953587)) (node (lf 112713566560397) (lf 112160789856286) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621353597059760168) (lf 1130537656821645332) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 17044108140551) (lf 734170311808974864) (lf 134156257230956) (lf 17044108140551)) (node (lf 31339772813353) (lf 7822194185559232315408) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308438262509879364) (lf 7527136367765052981292) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443416757) (lf 1044926383417786406) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 101164197019656) (lf 13221568645)) (node (lf 352291) (lf 864777994370547742) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 7527136356769936703512) (lf 17114341567) (lf 17114341567)) (node (lf 761933) (lf 9371864829330008408128) (lf 761933) (lf 761933))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 101164599672846) (lf 7453250302387237781643)) (node (lf 1417387) (lf 954863182198366262) (lf 1417387) (lf 1417387)) (node (lf 57729259987013) (lf 9371810766343270563868) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 140754333794312) (lf 1990819) (lf 1990819))) (node (node (lf 9731940489) (lf 3342691) (lf 101166076067876) (lf 9731940489)) (node (lf 93091568025198314593337364) (lf 15033172035) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436399631) (lf 8264952085320225423400) (lf 5436399631) (lf 5436399631)) (node (lf 7449960491) (lf 11006148635) (lf 7449960491) (lf 7449960491))) (node (node (lf 100615985488007) (lf 954852740864573456) (lf 1153049058962374692) (lf 100615985488007)) (node (lf 12953526455) (lf 9371765723749927010320) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672326) (lf 116559775957036) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783987) (lf 1130534360702631992) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 7305658325498614562824) (lf 4765048839)) (node (lf 125906229436549) (lf 1144003926154002462) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953559225) (lf 9371900836136794882072) (lf 12953559225) (lf 12953559225)) (node (lf 8523604055) (lf 7896161338824648720460) (lf 8523604055) (lf 8523604055))) (node (node (lf 95117487743115) (lf 3293509) (lf 82473304375316) (lf 95117487743115)) (node (lf 11611185293) (lf 918839882200670272) (lf 11611185293) (lf 11611185293)) (node (lf 13490512009) (lf 7527028273677414498334) (lf 13490512009) (lf 13490512009)) (node (lf 15638241445) (lf 1130537656284774412) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004465171) (lf 3482023) (lf 135251071254566) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 7822104113566684741648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223433) (lf 7896107275837910876200) (lf 6510223433) (lf 6510223433)) (node (lf 130307833233580) (lf 15570526312) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1261021641035644936) (lf 756694357796782104) (lf 1153030368606601272) (lf 1261021641035644936)) (node (lf 516139) (lf 116557896908816) (lf 516139) (lf 516139)) (node (lf 14430150857) (lf 7527136372163099492404) (lf 14430150857) (lf 14430150857)) (node (lf 2105591) (lf 1130534361642156102) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138821) (lf 1711431637323710524) (lf 140754334613612) (lf 1138821)) (node (lf 1269899) (lf 10939990040) (lf 8707908152260916215888) (lf 1269899)) (node (lf 9224227824150015983770) (lf 86871619387416) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761883) (lf 7379562420672666271798) (lf 761883) (lf 761883))) (node (node (lf 79791760605864921497911300) (lf 3440927) (lf 8707754990291166740488) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 954857689941966892) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 9371702679952213475356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821471) (lf 138004279394331) (lf 17248821471) (lf 17248821471))) (node (node (lf 1171471) (lf 3424597) (lf 8560226080294565445652) (lf 1171471)) (node (lf 1581229) (lf 963882476215304259) (lf 1581229) (lf 1581229)) (node (lf 59928551710733) (lf 7896026205547059920926) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577798375) (lf 140754333843470) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 3441021) (lf 134153707094086) (lf 99516339626117)) (node (lf 135802102669463) (lf 9371657637358869921808) (lf 135802102669463) (lf 135802102669463)) (node (lf 7718232147) (lf 7527082324569524437036) (lf 7718232147) (lf 7718232147)) (node (lf 9224480056519836713138) (lf 1044925283906158628) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409359877) (lf 141304358772929) (lf 8559955857719852957704) (lf 1409359877)) (node (lf 10551960965571011592206) (lf 963856087936163868) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 9371720692151699734552) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 9371900852629469298742) (lf 1728667) (lf 1728667))) (node (node (lf 6198790635083801870468) (lf 3391789) (lf 114358605185036) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 1008905283517022260) (lf 101716168335497) (lf 101716168335497)) (node (lf 6912925767) (lf 9371756723147742019612) (lf 6912925767) (lf 6912925767)) (node (lf 1925349) (lf 1130511267736879112) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898509) (lf 3375457) (lf 7305739397988488773654) (lf 44531361898509)) (node (lf 12148170899) (lf 14228676692) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 9371909846634584522782) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621353596925313064) (lf 10403102742) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 47832447049751) (lf 702640711203520528) (lf 17181818990) (lf 47832447049751)) (node (lf 31339772715033) (lf 6715425569931664982032) (lf 31339772715033) (lf 31339772715033)) (node (lf 14295916693) (lf 105564659515436) (lf 14295916693) (lf 14295916693)) (node (lf 69826975260759) (lf 1130537658029604902) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 127552476479496) (lf 11074183301)) (node (lf 1400995) (lf 918821190502998046) (lf 1400995) (lf 1400995)) (node (lf 1564831) (lf 9371810764144247308312) (lf 1564831) (lf 1564831)) (node (lf 15101305037) (lf 9371900858127027437632) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957888523) (lf 3350935) (lf 129751902421006) (lf 24740957888523)) (node (lf 1925291) (lf 1008906383028650038) (lf 1925291) (lf 1925291)) (node (lf 57729259986953) (lf 112160655638556) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 10403020812) (lf 7852597349) (lf 7852597349))) (node (node (lf 936828446616682632) (lf 3260777) (lf 127554355527716) (lf 936828446616682632)) (node (lf 99517816152213) (lf 17046683683) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449698319) (lf 7527091329569755938856) (lf 7449698319) (lf 7449698319)) (node (lf 1941613) (lf 16845684774) (lf 1941613) (lf 1941613))) (node (node (lf 6715326495144419672198) (lf 963877532305375248) (lf 8707691956389057855526) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 105562780467216) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038389123694614) (lf 9371909854331165917228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783959) (lf 1130512371275055172) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13355786375) (lf 3522833) (lf 7231952413996934955016) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 810740302842593320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 123155503644696) (lf 1597507) (lf 1597507)) (node (lf 8523603999) (lf 8265105227498765598796) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552835723) (lf 3293511) (lf 90169885884436) (lf 112711552835723)) (node (lf 130303739076749) (lf 12886237248) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 92369580261406) (lf 13490495625) (lf 13490495625)) (node (lf 16443547845) (lf 10403037198) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190542357) (lf 3228021) (lf 114361557975096) (lf 46731190542357)) (node (lf 1499191) (lf 6346382602065745772560) (lf 1499191) (lf 1499191)) (node (lf 44535388905489) (lf 7822338313941447966760) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307430383788) (lf 16846258284) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 84122774184073) (lf 810731500307120152) (lf 1153035866164822072) (lf 84122774184073)) (node (lf 11584834534455200006170) (lf 9371954874934276915216) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843415) (lf 9371810779537410097204) (lf 1843415) (lf 1843415)) (node (lf 17248985321) (lf 1044949469739221019) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1138823) (lf 1720444884563640414) (lf 1130538762775740532) (lf 1138823)) (node (lf 10478164998020038606860) (lf 1143997876692082712) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 7379454317788934766616) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955020955674) (lf 105565330604086) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 84122371432583) (lf 3178789) (lf 9076734907762302648328) (lf 84122371432583)) (node (lf 31338833158153) (lf 11543085091) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377215173) (lf 7527046286976412385308) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345474257) (lf 1130480481410842632) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 2080497675) (lf 3359063) (lf 9076897043945958047764) (lf 2080497675)) (node (lf 1581201) (lf 13691543628) (lf 1581201) (lf 1581201)) (node (lf 59928551661581) (lf 7527136360068471586846) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 16845537300) (lf 16040911047) (lf 16040911047))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 129756331606096) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 7527028265980833103888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309199059) (lf 9371756731943835041836) (lf 16309199059) (lf 16309199059)) (node (lf 64329148440629) (lf 1130537657895387172) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 82472499068936) (lf 2483134469)) (node (lf 855771350710796430) (lf 10940022812) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 7896017195049270280216) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 123157516910646) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767399558) (lf 3391797) (lf 135249326424076) (lf 7379454317793767399558)) (node (lf 15637749925) (lf 12080930868) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044231) (lf 8264961085922410414108) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925351) (lf 1130517864806744072) (lf 1925351) (lf 1925351))) (node (node (lf 10035389073414974177288) (lf 3490145) (lf 7674728322658879438870) (lf 10035389073414974177288)) (node (lf 8929043885775664726162) (lf 1008923977362178134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 7527046293573482151976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241449) (lf 1130511268676403222) (lf 15638241449) (lf 15638241449))) (node (node (lf 87421443301511) (lf 774698305241579536) (lf 6789149506826970382372) (lf 87421443301511)) (node (lf 35737953443865) (lf 98965710602256) (lf 35737953443865) (lf 35737953443865)) (node (lf 14295802005) (lf 8265042159511796252716) (lf 14295802005) (lf 14295802005)) (node (lf 69826975162423) (lf 891813891691561016) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 135249057988616) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 963857187447791646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 109961363914776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832738461) (lf 9371954901322555981888) (lf 14832738461) (lf 14832738461))) (node (node (lf 24740957921293) (lf 3473729) (lf 8781388847497343172622) (lf 24740957921293)) (node (lf 59926403915789) (lf 12215148598) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 9371900838335818137628) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 1130504670935449612) (lf 7315693637) (lf 7315693637))) (node (node (lf 10134659219) (lf 3195245) (lf 17181212708) (lf 10134659219)) (node (lf 103916265447573) (lf 5756068777307456864272) (lf 103916265447573) (lf 103916265447573)) (node (lf 12322920481182422974478) (lf 100066832859176) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 7315693645) (lf 13154607172) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026205551489900678) (lf 10939924496) (lf 8707908129171172032550) (lf 7896026205551489900678)) (node (lf 12953526441) (lf 8265042144118633463824) (lf 12953526441) (lf 12953526441)) (node (lf 14967038151) (lf 7084369478396991160372) (lf 14967038151) (lf 14967038151)) (node (lf 16577650871) (lf 1130534361507938372) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208417415) (lf 3277079) (lf 8707691939896383438856) (lf 11208417415)) (node (lf 10847144904496058220550) (lf 918826688060915747) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 680003) (lf 7526983236581629083676) (lf 680003) (lf 680003)) (node (lf 17114587351) (lf 8265105231896812109908) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293082253) (lf 3375437) (lf 114359142055956) (lf 95118293082253)) (node (lf 1958059) (lf 954873083104755784) (lf 1958059) (lf 1958059)) (node (lf 128107132035209) (lf 7527046288075924013086) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1130494775464869902) (lf 1892455) (lf 1892455))) (node (node (lf 46732801187861) (lf 3162487) (lf 135252279214136) (lf 46732801187861)) (node (lf 65424767508519) (lf 7526974222785304559632) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912724066449) (lf 9371864816135868874792) (lf 114912724066449) (lf 114912724066449)) (node (lf 1648386740300103782) (lf 16846323828) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 101715094446217) (lf 900809545872900120) (lf 8560181070686570725444) (lf 101715094446217)) (node (lf 1548443) (lf 6715317487938654404632) (lf 1548443) (lf 1548443)) (node (lf 15101239497) (lf 7822338320538517733428) (lf 15101239497) (lf 15101239497)) (node (lf 2105577) (lf 1130534362313244752) (lf 2105577) (lf 2105577))))) (node (node (node (node (lf 1204363) (lf 141304358887647) (lf 5460875831733246869512) (lf 1204363)) (node (lf 846763051944411276) (lf 878301993364799516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499765) (lf 6641602569237720039448) (lf 499765) (lf 499765)) (node (lf 2056413) (lf 109963377180726) (lf 2056413) (lf 2056413))) (node (node (lf 110512261111943) (lf 3162407) (lf 78074720927756) (lf 110512261111943)) (node (lf 10920724715757726105608) (lf 864790088998453300) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412670172896167502018) (lf 9371720694350722990108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827459) (lf 1130485978969063432) (lf 827459) (lf 827459))) (node (node (lf 87420906365063) (lf 3490135) (lf 107762206408726) (lf 87420906365063)) (node (lf 12953395345) (lf 1144026463994478659) (lf 12953395345) (lf 12953395345)) (node (lf 100344827939107644646129676) (lf 7896107270340352737310) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15503777959) (lf 1130517865612050452) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957683957892) (lf 3506559) (lf 129757942218856) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 9371702673355143708688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929188018558074372242) (lf 7822239236948668891180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 1130512369261789222) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630814725) (lf 3260675) (lf 7674521149379438624776) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 774706001822973982) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 7822239225953552613400) (lf 8523341855) (lf 8523341855)) (node (lf 6510321693) (lf 7822338327135587500096) (lf 6510321693) (lf 6510321693))) (node (node (lf 80396297311661228071944203) (lf 3359031) (lf 1153002877996924942) (lf 80396297311661228071944203)) (node (lf 15637749897) (lf 878307492667850806) (lf 15637749897) (lf 15637749897)) (node (lf 8486466154191170060422) (lf 7822284264148849655836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1071941932593037320) (lf 1990891) (lf 1990891))) (node (node (lf 79724190736521) (lf 3195235) (lf 8707800033984021921814) (lf 79724190736521)) (node (lf 64325255864357) (lf 1144031964036055126) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436432455) (lf 7084360464600666636328) (lf 5436432455) (lf 5436432455)) (node (lf 7449976939) (lf 1130533258909286422) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782161559) (lf 864770297789153296) (lf 8560118002699601379364) (lf 118209782161559)) (node (lf 101717107974313) (lf 7527091316375616405520) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426781003847) (lf 112161729380396) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798732086116386390070) (lf 1130517868027969592) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1543626759) (lf 3178765) (lf 8560027915313891016712) (lf 1543626759)) (node (lf 99517145063557) (lf 10603487262) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028280) (lf 112160387203096) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 8265105225299742343240) (lf 794719) (lf 794719))) (node (node (lf 42333143932933) (lf 3178821) (lf 7674737325460087685134) (lf 42333143932933)) (node (lf 11068532865973856059404) (lf 1144014369366499382) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 123155772080156) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 1130517865075179532) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3342701) (lf 114360350015526) (lf 14161207443)) (node (lf 134702859460773) (lf 6715299469142098378768) (lf 134702859460773) (lf 134702859460773)) (node (lf 1712209) (lf 105564391079976) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 16845946950) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31337759301653) (lf 1143993478645571600) (lf 8560172056890246201400) (lf 31337759301653)) (node (lf 516157) (lf 8265060158517142978576) (lf 516157) (lf 516157)) (node (lf 135804116164759) (lf 8264961099116549947444) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 1130517868967493702) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13745036271623) (lf 3375389) (lf 7305793433487435923464) (lf 13745036271623)) (node (lf 11342766215) (lf 1008898686447255592) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 9371657643955939688476) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3490125) (lf 135249863294996) (lf 112711552835717)) (node (lf 1958079) (lf 13423108168) (lf 1958079) (lf 1958079)) (node (lf 630859) (lf 94568603549726) (lf 630859) (lf 630859)) (node (lf 7047274535) (lf 1130512367651176462) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235091) (lf 3309943) (lf 127556503011396) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 6198817656675055681552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229187940496) (lf 117659019165736) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986913395) (lf 2097307) (lf 7986913395) (lf 7986913395))) (node (node (lf 828746454143238280) (lf 918841536568459288) (lf 8707800059272789360708) (lf 828746454143238280)) (node (lf 1564827) (lf 85772107743256) (lf 1564827) (lf 1564827)) (node (lf 1745049) (lf 7896161325630509187124) (lf 1745049) (lf 1745049)) (node (lf 1153056760913526968) (lf 1130533264412213352) (lf 1153056760913526968) (lf 1153056760913526968)))))))
set_option maxRecDepth 524288 in
private def p38609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dae4968950a6d34bbc4a4528b80f64a2a97bc6ef0b6a4bda91cc4792471000e02c81b1000602429b3c37d26a14d9646789530e4d4d8e38385c509654d86996805d26bf25440488859925a21629aec1f500d602d21cfc71b00de12fa1cec39d07f60e7a9adc041027e4c72971c24325c54d461229350a6b309141bb829304f24bf43965357802200340e75355801a07429a9c245052209dc9818090a6a31bfc0318278897311ec25c534f848a054c0ef837504f206c4451887792ca21da25ec07509790db612f819506d30db41f98368a69b080c330843f103248ac118527d80f649f29a5c5d909714d2635587bd127e261c4bc53478832108c6c553458c3e1864226882483af005c08341d383ae00640e952bd8fa24af29a1d343268a453c14b9170a68b0a6c14e9146a687413c823829920854d0637d86cf0efe1c944a4898512ee1efa99fd1b322ae0d0c880533da04a41541a19042a677092c0258268a67310dc33192d4a66f0ed41d383b118754cd60ab81968edf007c07692408ed71dbc357876aa66715d4327853ca663191c06d92db0eba0b7c997c9911163259c45848b391ba22ca996c6fd0e554cae3798270a65311241cb532782ae0742992c8cf12a54c8e2b28e7284af090c01b82d704ad4c860ab819ca63f064c1b3531d8182041a92ac20b24aa18d298bc183262d23364d083ef11ba233298dc383133a23064c188c0a63311e437784a70caa16e423053178caa1182112c20904494c5606081048b2f165c3c7496d930e25b2989c0c102514c4612782c900514c3e1bb8278a61b006c364530b88e6019c259497192ca25c2984c32d081d4c1e0288198a60b093438c86c8a60724f442945d582be17542cf530184961b2244cc89910ab261c42a52ff8e5209dc97ec93d12914bee2d392f9931e243e4c1890ea5ef11e4277804709494bd636488030f1618d24c5c00b112e261441a484993162124979c9310d094bc6238848aa5df261447552ed86ee3532975c24304ad4ba603580b0a5cb200c97252e788e21b44268848aa5cb1e1c31a52e3867a1b4c01d825891870eec44f898511854b860ab8198821b19ec229882682130424007810ca477112c91d52d5a5aa1a1296fc8010cee1f7441252dd840610ec0d48230a5b7108c3ae880ca5b3106431e865d25af1a1c96ac45d25a724dc49c88d88477082c11d52cf8ce64b3a968c6390d014b3e400882f088e209a0d0c5cb0337212c44740b9833600440d040b78172003405b483b80a2128241cc00b107620e23a5c74b0a0d4b360628523020d130603c84c0a59720043e388250c461e3a964c687258f206c962c997125d21ee4c1887a898311ec2f0871b09814b0e2288828a5831b9424f52bf8da6095a439c47b10e54af62268822a5771be439652b9865a0e6295bc0510339231695388c4a56b26144a4529b84124a6a414c8011051231e4b288c6a237016402d8057256e4ad486082fb22354ade02d805d00ae432417d915ca56b4ad402d80550266457c951c47b25454ad60998057256a0bec86552b58e3e0154959c4e125214ac623c824b00a600a2297c6eb0a5e127a957d2ad0e5525864c289609087210c4b94f099e163c2431a52ada54e252a955c6f300a6128a954c92d11cd4a9e4c38898a54b0e9460852a38bb6138425d52a18e224a42439c5db09c212fa0acc159081d211e4238872818f083c063529f85f20bcc207529d81b2036c64e529b8c6a0fe4113529988f612ea948c47b09794a2e23d92908f130d4437887890f55214644a868710a224ea445d28b11154a5e2aa9295909a2242949c92f0d0d4a4638f84bca51f1c7414352238ca2488a946c4310445240e481928b933224ba944c191030600a2111c65504454a1e23d84c0a4f349e4343528588f61c7c2605275841249d22cac5950b7521864bd8860a4e7082493952839332240a472c17911ca21c64b2887092b325ec4ac52818c9e14d245ec851117949fe4c388e0a4fb1c7c143527b925e245e4cc8916920f2204498484d909a241a457c98d115d49e69188930a4ef245c4cc8988923f24e448f484b9096246a93ac65724e710ac11252258cae4892411c801104549c6395926f91c2261c4a5526d8416083c0944749a4ce1d243b3526b9172260c4c752698d721afc3be52678d5a1abc3be4887910e264a932c12502ae049c014526387424986201830aa4bf03f4112525d849e0944207525b851e455291fc435247d4966426886b0271495e4698881931a2202436d24708b1213e427886c847b049c11e525582be08ea45bc98d116d494e23e847f0c6949462c585aaa49f162c2e5524d865a492e163842d081d4926100864b0429491e91888d2a48b10bc921c18908c149061128221085e067291fc325070548f6325880aa477082c0dc823aa4731bbc2525237912e24f64c2889e91b7214446d4837906e24f4355523582ae00a2919c20b047948c64c6898aa45f2344916c999111548ae4cf88939272224a4cbc999132d48a63558949130a24f2913c99713322342912c2090202488e2188224910f213c44352218402035c10b921f8272219e440898d10cd487632f8686844708240c5822288c30824111445f88c20f7c22f521b840218fc20b82148d17080c331843704611a26345860b0d1148661d6843508bd485e3a684090c69) (ReplayFast.packedGroup 6 0x5829d4c6cf0e55387601c93a89a3f1b6c2464d0b9a16347c0d48e1c9a1706b40d58d0aa7ff16dc25253fd8c4a1a6a9fdc42b08c14fe62228236a7ef0cbc0b053f5866605829f9c6570441254e31585348e5f1b444c1472d908a254a34ec72f0d3a1cb29f8c9490e494fbe3678278a7db16e491c53eb80de4a629f4c06f24814f9e33d823ea7cb141406353e19f163e3431a52638892498a9edc84111494f66370873aa79f430c09790a6a7870314293874aa7774eb4368803d129649fc24653ad8da21ca29b8d37110b94ea628992e6a73b018490b538581ca00a29b1c67524654d86328842f04494d6628980390da249c4973535380d607d405853318ca2088286bc5470a8a435a95fc6d1265921c63668726801721c4005525f8e3e12fa920c711097d48fe31f8684a443494c9dd428785520a1a90bc6ff26b1266602d9352931b133c9b04987841249024c2c4212441122e238848a93071bfc9e1497d80b64ea24bdc423266125a6402921692cf11e49f0496580e64f6a4a3c04127b1251603493ce92871c349d6494186ee4e1249cc05b130d24de2399362925b019c9ce492b84864afa10ac201042908b6101822c8467080c11949298cae497a12dc24304b509661218258842f080410b421984020862109c201042512262388488891f11c424748dd874a48fa11ac203046908c61018230845f080c117427b848a09ea259c473096509d61228274847b113c11e489591ba2252444c8dd111121be46e886e915b24e44564913927224da47fc9391225233e49c88fe90fb24e443e483f919e20fa422c8cf1089216e467885a908324b442048ef925a23ba432c92d10c923f64b388fc91eb259c47a48a992ce22a2435c96710d523ce4c188f29173260c45c48ab931a22aa1f7c98d07dd02fe4c680be91f3263447c48b5933222d245fc999117d0cae4b2832a924f25944be42c592f60b1241ac98510691e164b487848d57251c3554925928a1aaa491c9430d5524864a086aa8c2f24ac30b4909924a185a465c9270c2d22d64908616915b24a430b48ab9246185a2c9c9090b250fbe46583ee865722d419542c591560b1241fc8ad0589002e41f800a907b20f40054835906a002a420c84100152116422800aa7c71afc3b3539184124e42995c71709712176033885c897b11ec25e46d984964caa2cbc8030b2d095e36c82568bab11fc2ea474b88fa1d2a971c29925c520ee23c883aa54701e4951452f88f214ba960c479258121ce03c8872a44708249114161841a05823c7c8030f1d20964008824904f2004413450788fa141a10fc209043d08861048220844f08241134271849609c2137c24b04dd09ae125826a84db092c13644a188f21282253c479094d1d36402874c897f11ec25f433784a20cda2cfc47f0b3d09a612582688473082c11c423f841608fa11bc20b046d48f6212923c894711e4251449f88f2127a947c077251d4ec638d93b0a5bf113496f410d90020432955c47925554f8629684a2a7bf100c1fe8398a7bb06cc01453db8556050c05953d9857a4f5e0a380aea7ab046c01442798dfe091497e8278a7a7139c94853d189be4a429e7c2bd028602ba25dc47b0b7a12ea9e6c14326ed4f2e00f8102a79301bc95ac71725210e7e273847b0bb20e7a44fc6fd113e4ad4996538fa4960c82926c44924991c6638c877c914f233c45348eb85264e3a44fc24508e6227c475827909660dbc2de81d4a78f141429c448b8072036c24552ff848a4bfa9b5c04709de4d72473d36b11cd4f1633b92c2a5931984964535185264d429e1c293012a4bf697e872aa51f09341ca928e87130de42e28e1c850f09341438389253d1dbe32b876ea6fb09349be53c18efe1f0c4be8965129e1c9a9a5c71b26954efe498890d931a243293ec2a924f94ef692b8456a7774b9431a815f0b3d4a1603d9284891b11c424653b9848a09e29c7c2450dfe4e3a9dbc12d011d49f6126927c84ef091413b491b8c2e246c4c18924a4fb0e2c93e53b58d9e4cb29bec71d26f94ece937932ca64b216c9928728a74b07dc9d245af8b5e18d29d8c47b00f2178425f534f80c64d3a9c2c29100b61c249c253af8e1a1cea9d6c2bf0e75261e0f183412751255e4c38956a7571b6c2d2879ca7530a441bb88c30129258e4bd8962a74f07e49d2c043016913b637284eca747229c3ce88cf12e94e86339869a89db16dc27648c9933223241f7539f820206629cec37510b94e6e0fc804301614e66126927ca70b02543bf87c3270a229a9cbc7d707394e560f780b4a727010c05744a588f212929c8c655044121d64c28874a71f0dd413c538391de4e0c3e1538d85ea103a1abc3570696103a04ac24501294e2e39f875ea713054c0d85371a6e223ba298c5310a4e18d29c3c7c70d914e164678980927f261c49f86aaa70724b44bf5381849a0a1a421c84311cd4dfe3e1896b12ef26144bb530f848a016c04ac709261d024e049800101294df61c68286a6f711c4019848c89db11e427648e19102223242ac2cf081d1f1642a88e08f831f1435087c0a6f30914384837d04f113b602884ec90bb09143858278817f217405f44ed89da12929bbc1fd057a02da9bac4530cf608ea9b2d365114d4d461ba834111864d429b9c5b703314dc649688a4a6d74dac392536f8c4a14ca9b6c6cd0e55)) (q (ReplayFast.packedGroup 6 0xdbc9c4c05903ba4e22adac5d9073556ce106820f04da092c3598028ab6310dc22d55afa85e225aad6c1ab045d526e38f807b293556ae0c9818b07b956a61ad826aab4f038410b437f886a0dfcad2c45b2b47230446a55a18c7e539aacfc1c3039200a2acec661040218fc455559b86c2559a914c47908fa14ca3adc08502791d563ad8755245156662258679039608eaacbc63f2ae1565622581b9046d564e33c81bb047156462aa958f909a2472ac6c679037608eaac5c44b038e08daac4c63f2ae2561e4838684ab0b15ac32f95838c7e5606ab8957f920e1a1aabec1150ad608cc4458688aaf71a2409c957990de24eaabbc089027955d637793ed094a55ce07e822687c308cc170c88b0d090b7617083e105b955c621080d7042d47f62c28536a12b47f484a84c9240d55be26284d320e155b68ef906f09ae4772ab5c6430f36203c97c9250a45348a439455698ba618d28ddc647299254a2830d061238a0a548dd55678de209c2ab2c4512ac71f3c33b8824aac3062c9c8553f885e54fa96dc63b24f24b6aa68c4ff29a1557e2c588b4aabb09f41ce55438fba550aaadc6731056209e2288826aab319449225557933a2062aaad2271031554e07c8220aaa3111c4179546aa9f032410f554d8f360d1aaa5c83108d955261ec952caa8f109c1e7846caa8b4ec492f8398aa3b54744c75543837e0e6aaa0c43f0cde206aa9fc189043d54f6376826ca9f3058ca7c48cd919a2062a9dc15b2a731e2c2cf53a1905e4e82a9bc3d108d954d6376826aaa671f444125531885653c2a97c427225954b6215846caa5703e493a55298eba191c40755278c8e4b6aa92c8db1201548e3cd926aaa43058c2d4551f89fe1472a8ec90f0b55546e1419328aa332104492551788722062a8ac5630d01544e20f879b101503ce48f85ca81cf03cc073551186120e72073c0e70051543e1968366aa1b189429c550b8dd61292456c8ad132554263d681a30739541e22c9505a48e2032935c41f24d6202aa81c3832a03230444754ff8ca21182a7dc43129f553f62cc8160922b222448a54fb8ca2531aa7cc79106cd53de07b821ea9eb13fc2ac54f382c60da2934c71524d153c622083c708d9534e22794d2a9df10fc40c922b046553b638d84b8a9d7265c40c54e98cda06bc25592970469539e0b68214a4d749ac1a354e583261182a71c90f0b4d53862f78e70a9bf17e473554dd8ca24feaa6dc7b9103153662fc8e00a9af17e463242198836190407081770431535693393aea9a719d40919232a9a3147447e8884923f247c4cf54cf8f5a2062467c8cf13255336378826aa997141c31a54c9932223f428e54c781ee089243cc88110f153160278268a987068c3d6839aa9831b9c13554bf8ca249caa5ec651044952ee03c9298a25b11041e2846ca0cf21ac4485039a25a419c03380652071419e896906700c640f2896c05900b6017489654b983de4c9aa5bc6e727d3011413644e989d24fa2462d46d067e231210ec21d0c6952d60ab81f103a948d6038923484ef1c2c13b54b390b225449d4511b8122446c04954b18ce62092a57c0752569347e2d28d1ea95b00cc4c654ab8dfe1caaa54c5bd0971529e429893d0a795296025826ca947137425254a188ca103aa3dc6f328f5527e42c808e8573013c15c549d8cf248caa4dc6f300a6512aa4cc07707164e02a4bc04f0de20d8413754958ac631baa49c9190b8d524602684a0a7ff13749ff548f90b225449d6548d8d9e00bca45c1e31319129e3798053094d5226062874aa80b2164a02548780660242a40c07b2901521631a948382b6167aa40d2870be64a429dbc02d00ae4edaa3fc5db09ba497aa3ec2b306b609baa3dc053094951e693792f08baf175c2e88634a8ef077404854758b6e20eaa39c6f309d6259a9f6c05127d9259e02689669197147447e88ca85730ae4373947186b209baa36c33f28d951be36f92f0a8db1b7412c546b8a061d32a34c32d0735231646283baa8cf1c1413b428780f60a1a981c70500b604c4047930304ed518ea3182870d5a09bca32c349253d518e172835504d15186171840e85db0d54176545fa4e24bc2a2ec06306ea4ee2a2dc5db27d551664878908a89b00fc263944d04b1515ea1e894aa847508c0595455865a11241cd54538d5a4a42a28c6ad04d9513e373826ca89b4a9c4a5932c85db0bb4134544ba70209bc926826ca8931bcc13754478de609b2a22c2e704d907ce03581f3015d510e0228268a55f4b8c36992aea8834a9c4a58726a87f01b415580aea87b4a9c12c540386ea500aa1dc189287310bca1bc65708c150d601f86d30e52252c93f92a725e24bac28482d126b550ce369872a8a7b1bfc14a82768a6f14dc30e853ca8631c2c033942f927a09da9d9c6d1276638729eac15727aa4c9aa16c44b073516ce4a5927f0aca4b9a2d7c5b30b5d504e3689412a8571a14a14c8ab12614ade0ab92b6a84f0cb41b14597866a165aa12c2cf0d9150760fc941ca847181c05754218b72129a285c50b1169507e28892e6a83b16840cc541b889a103a934d2690fbd5066440921aa82f0fd411254158d9a1c92a09c8e71c3923ae03188eaa823252c39253d780824f5aa07d27f12961a72a06c453281719ec919540986de09e2a03c64f0a6550164a8869ca8071b4413c5401830a) (q (ReplayFast.packedGroup 6 0x236c22e56258896103ab11c44f061551160259444ac4310bca72561f835e58763348230ac37192cab8561989261bd2142c6c92c1a0a141cc561788060bc2b0ac34f05e1584e3c9893eac230b1c178560f885e0d9ab06c7cb0faa1b2216fc0db05bd50b6196942ca9d310bc2305463887653a2152c2a528c5579e37f95e6aafb197cabe42878e3e0a1aa26c6df28994ece26593b2a6b313449ac476f801e1dbaaebc7a72bad55d63779574ac17197492756098df25052ae3c6cf2b8d3e0e36e8f82aa871134aa1542f883e50baad6c6692b590236017808ca9df19bca7754e7883a539a88dc02d2235164e23b8592817f081c05f432b84920caa41fc247107d0b1612382c4a6a3077c9a855a78842569aafcc66f2bf1536e21e94daa5d71094975546f807e51baab5c2ad2ad509de0338276ab9301e4ae455138c86544a68fc03d1a3d52e603594b8aa53108ca9454c78862531aa72c65529c94ffe02893fe85db012c176547f80f251fa9a5c47b269524de0328936ac0f11149b14929841224a211ec20b0479581621582229f271bbc7c9544780a6511aa5bc2bb296d497e03d925e8db3014c36c5603888a5632ad3c6492b4d5806324845b24ae569aaffc461044a030494455fd8322089aaebc32d0326575aafcc43f103153e6212864b110248c410a94f9247957de321816f084a0852af0c27d2651536e33394daabbf19cc2268824aba3105422b5575893e195caba55cb8c8a55c2ae1c66f245a265c118837910313fc63248ff0ab67198434255a981ee54faac8c0f92ac154f6225832d03720f04a10c7d107354f9e32e923e8343068411853e18756117a9ecc23320ce04ea005c0bb006a002a9ebc669035608c29c3c685258b4b1440c537d8cf6114c412537389fe190430b530d8372112c1cb52eb8c96085a86bc65704493fc606c82169fc31f349c34fc188a64f9a7dec06d055602ca1c3c045056a54f21c2c38707ca0e123bbc73f0eed3ede3369297045d3e9e332858b2b2217227ccc0310da6263229ec05b0a793e4e02894209f1f00fc36f848c9f0f1c5c3be4f838686096277cc6eb2ba13bce15983669da70dd413c4ebf8d6e1d9a75cc03f0dbe4baa75ac01d26192d7675a8b5d02de2dc275ac17702e22d5a758c6d129553aae36892f089b7136cae1452b89b614aa753d279101914ae29592aa9d4b0f0c1ea81d285df012c1774e9980a654f2272c4e51ed913e64b8879c89cb18cc769862109ca0a2477944e59d7e3b4c27c82891d4a0bec7538eb51d323aac9ec8eb92ad613942a38eb09d4f3b4c14484f91d7e3a9417d8ea71f823be47de956b09ca151c7db4ea79da60a2427c8ebf1d4a0bec31986290c4218bc14b8fa7229a55ac27293e105fa435a752cf831d4a3a9c1458eaa9d7f3b4c27c8f870ffa3afa7c3c2890c661884779d53d05d2012c02995de9d7f3e1c17d82fd1d7e3e4c7798549229a0a6c7f84f8b80a24dca75fceb51d32152475f4f879f1e572c75c4f0386221daa769cf9906223b4c7cc85770ed53b4e78195e11f32052c1448f870dda54f4174804f1da61ff43f995b29da70a241358339041e08349588ed31eae3d9c78a8295053a13547a68f5126fa56a47bd8f750efe347c421c84327553e1eaf093d72bc20a247c34f03abc20a24006953d1e064f5c7c3c7fd1f0d3c0eaf08f9905120034a9e814509e613847c78f8b05fa3e4c2a88ef39e060a6c7794f8b9fc20a6c7c555e189f23a827ccc4f91d420a247cc86ed2a7a0ba4027826b06420f441fb840506ce1fcc7a8829d1ecd3e6614493d70ffa13cc7c3d56b1f073e1c14b82911f053e1e7cc828d1f0d4f5e7a4829b1ecd3f067e0829b1f0d3e9e14e93d69f1f57847d3828d1f1d578614a829b1f05572e753828f1d494f6614c829d1d494f5e75c82971f1d49b60f780ae85df1bb4177826c89f3572c144926d0e2613e49ec526d9e9a49b47a8828905164f5aae5d26d05123d447b3829927af4f5c7a4526d83fa49b29ebc0452a7949b69eb828924da18cc02386210082572caefc5350ed5572e0a695dea4db4f5c1448311016e003427384f51eba49b47b185471ddd4f5e14486330c42572cafb80b527ae02bcafc84ef0a6a57841888768abf706641b555e1841a083caf055f9841a083c36086c3005157de03695f70ffa3d247a6828f1ecd57de144953cab97053414495deaa7b0ba4a9e547d8de251f22dcc5b92b9557d63fe8366abe71b9c15b873a90af218442b489991324b8aaf8c149008202caaf7c5fd094d57b6146808eabd7180c2f884b8abd319bc11955e78d9a0a5439455e58c9610944065001a45e116a7c9cf93053640029b9c20d04124dca005c00b02f1578e464892eabc31acc35a8028abbf13d405b55c1ab823d5aaeec1f909ea02d2aedc6b30d821da2ab5c71327b150be0b8956a9db350bc4a44ed3841a083c76992b1005a00cc76c55d99eae13247ae55b387ee1014a6095b3009e0d9aaebc3c306cd3b4e018802d1da5566e027959aabab005436455d38e1a1df2ae8c4eb0a5616d424f55cf80ba12caae6c20d0412013c0cc55cb86c2067aae1c6eb2b855726106820b0bb60742ae3c6fb0e5552cea59808eab8b1bac27595c38a56128a046c05903ba0232ae0cf5d098e3d9aadfc4c7265956f638b92b2ab77145c26a92f0ab731e841b355b78b7a) (ReplayFast.packedGroup 6 0x33440f862e901f203c37a48439086347a947c02f1f6f078c14e898c8c5f3a1470596330c5e087240ec36506ce013c136462f903a1de43bd80cd1ba2188419887a10f1e18bc2cd8e7f0c0e31bc43e8e370cb248640d688d311aa220443d961b03d2337c0b1960e90fb2074228839910fa09f46c1487d903a114420c880107320c14207842f19be586c44088d308ba117c21b83b71a6254f4637421d8ef2033410e87670dd21bb437083692cde17cc30381630fa221f2669c4191c6e39ec63786432a0a486243ecc6f1ba239fc71b8659035a10d4ae881e9104321f446c421d88a2087428c87790ef60334310881f8e6a1e94b0c880f84c20c823b0cda1075a30aa32ccc6f075a38da310cb49168a1b2228cc0cd0ed6160c7398dd10eba15948cb44e59ce625ec6e8421d86621e8496540cd843a0334272851926021d8c3b08419100218843e692c30c52196c9268cec8a33196420c84e50a320b1cb1588010a1218843e692c30c321894314924d2ca6117446988810e8e0324975963c8e8f14ec27585388e7b1e443d3880b247a190c669462196921144400862125861f842168451100259ac7f0840504960d92310c62906a51466163962b085a1144400820b2c82497440f44e5885a11444008827104618a492e8b4909ca1d843b18fe089cb209c5a4842d08a22004314925d10460b1cb1588211fc1033610e842d0c42146406686ad0dd2099437586e106d20d9419789690b061f9c2fe8607258618642728199001a010cb2e44e5885a0bac11240cd843a18843b2873d0a324c043a780cd09ca0c346c140cd92d2200492680cd0cb64e72066d653083203322c8c30d251e0c2a28cc74f08a210644008827021a18a432d8677249a492cb2983231ce634c406684ff022a15941018233111a22441f7884d0e8e1562066cb47168639cc71b8d311cfe13fc08a86470aca06bc10182331f6e223425784b111f248c4455951f0a32203c2c8858f0072033436d95188c43208431049698f9e4f12410c265061a1cd43d286f509de4d0c6c14621843a10b441094890c5e101431086290c6625a496187e116920d941258fe0a91320844008451085a1064926925d16924c04b29845d11a248b469894891fc258a49615489858e1d34312939d8fce4b0a980c7e72c8120864138629104133b6b29845d11a248b4569d6271a6120862168451100249741638827104618943a6881f96923f822e9c32f0051087622888010ef61de410e85d3103a207c410874f0ec60d4c10584e506020c34777811519d9208632c880108a21de43bd830d06020bf49198821080a3d447a68eef1ef60e641bb965490434934b358ad3150229741d58115218d174e10e85d30ec6196613287350f4a58622e9c7790ef611444008f7f06a5125e163842d0412195c080924b05e20d3c1134353969259aa10ec7790ef611444008353103a207c10e876504ca1b8418682fd0b06174a10ec42d16920c0417e821d0fde1cd4b35862f080a1e3c9808364843b0b1c21684c30cb2492cb358331065e09943d282f1092e1bd41b49489009a17cc303859f043a066232ccf511e9a3bbc7b3939d1ef50d4e2c18779061a0bf41a9876505d21b842e9ce731b061594b2d435396920d4c39a87790ef611444008f7f2cd50d4e5a482fd061a1de43bd82c7085a114440083532cda492cb358331065e09941788497291219642e988212cdf1e943ff45d388a2174ab36cf511e9a3d9c1498d82acd710b4925925d06621b221a9cb490ef21dec163842d08a22004104924b24ba0cc4364826505e25224b358619104211841a987feacd710b4163877b08a22004104925d0ef2492c19886c904ca0bc41978497104a082440087a50f9e0da42cf821c8ba7200441286350ba6167ab34cb490d9158ce70596331d09599e211864b2c36221c40656658cae089ab31c4192ca6116c46888d3245a48c4406860b0c96595c65b47db8f220daa3ecc7db0fb1539632b842f29ca24a4230823d0ede59860c08028909f213c46c565f859a0c2ab2ed28709f5596e8ca914d051e457ab2cd0c521860a3c866564f88c2593c1125425a4ba5094207565797fa4b7463d5655822a3442b29c437086a3442b28c04b289d593e0248106ac9b089423080492639592e92b845eac2f0cc420747a9835e08b224bc4970f521bd20bcd61706d500260048178a8c3400496e4349885a0d24a305649803e0752b19d6331ca958e62c1919cac6758e4b19564791a648c440686432c6d58f6739810119bd58e61e983c307aa1d3c20c83a318de38dc6c1843509ca115c46988d7110221acb1c876b1ba2586cb1e8cdf085e435ab1cc42d07a6360c042880108a2492c1a59647043e58e2b23c0c925d604f466f8565020239cab22c1150cda08cab21c349081d58ce1e996330641590633d8453105158fe0c98226ac7b11446c18085019204d40878115281634c2b1dc77b0d9158ce1e183d508320e8c6378e37086a115c46988d7110221ac1e98d83010a200422896351ce658ccb1cccdf2bee58de2fe8e7aac670b1c2168209020258cab1ac2c7085a3fc42b28cdf027a08240649633a4960d2417847d98fb21b22affc6552bfd58c606d951f8aca547a16fc75d05bd58be46d845aac5b10dc119562b8ef251aab14c65b2c4f0454119497b8832549c4bd899507ce)))) (q (q (ReplayFast.packedGroup 6 0x4ac19c80cd0832117c46b88d5115221ec09580b70412360c6378e85059e0214400845120f24e3cb4d8e63085a094c17382e9069e0a846be8497204e1c8c2538e7b0b0e1694ab6569b86d2058c0f65691889e492a540ca0b076e2a02b31c1a3249d595e0d1823eac8f1f5c0e5839aac7f06a41c153f1834608ea6bec6552c7d32de33792dc9917191c28a880c8f6f1ec43db8c7b906e4fc23e6d063051e427239ec32d2d02493440196908e5b10d41d6845a85ff1f3440888331efe3e0492683530f9a20444198f7f061a31048bc84392d3a235c45488d3246222044688997245a04ac20c873d236631bc645808520b235f4b3182ff196e31ec337965685ff1d3c186812b010a416405b84c322f20b1c7c0842d25d649240b280c9006a032c178825304c60d2414f82a1015e0bfc1228055235e58245a3872c9afb0c3405b84c31f020b4419c844f24960d241a5915722021b7401d825b113a4aa468f9185008e07cc4a282368fb7058c3ed4c8b99163554afb94db1af217a46be4c4198820edc1d68d54988331041d58c1a98ab02140448c548f9b3a143e683c310021144b1b83530f9a0e8c22f88d311025a8cb31874f19be114440082c7085a4bac06482f106921fec7bf47cd9d0a200422887cd065a493431487d12586332617e83988f9b2004228963702560d4c19c96a32ca65a7446888d3245a03343e68bfd19925a6c0439047061a02da3e6d2311102105cb29812b06720334b2387ccad47114433d823d047648cc0ea96a1860225a2b4fc32f02ae0d8ab4ec45f08ba105cb4dcbfd075a32dab4cc32f06c95a5e20c880aad2b02dc82c56938fba20a2b48c32d249a11244028284ad1f1c543ef568d8ef61de4b35568b8f4a09841b455778ade55dab44d51f1fe15a1e4709644acd3097c1b1553d84a60d92a05c4171fe10d4e1ea8352a48709f41cc44e588a219eca05810c86a7490c1a984e4a4870d4c20c9669065a54f421c924308b95a1643f8d312cff48b4a67553dacd259c4698953d1d0959c620c962b886e58aab34c353083238dc21a967908b9599eb1789a0ac571174b14c8d12b7348b4b2254cf886e5912a61d5f9245748ac118524388922344469922d132e220492196670cde4a6eafc94c30461490e4688997299d2b4e30d862b0a752b3e469845c92bf09442e9435386a620444198f7f12be0624216830d159e0cb492683630c5a187c313863105ce4a6a567c439083211745a48acf1a6210e4468922d0cde2b4a567cd83248645e41d58ace92bf0d4c21c895f19bd543621c967ea48710b4227953f248603ac07d86190c3e08f4b1b8028a99f11240dc839b0cd6533a1a9c3531d0916467bf8f8124990d4e1a988010412493420c8b490b225434b29845caa1b0d4c21681892cca2004104924d061a04ac19c80cd11a6235c918886b24b204ac2c384191cc6360c71b8e73059e0eac04486470ade58cc09e880d0946145c8ee4591900210b4228820924ba19ec2c8940b860248ca51ac88725d50d4e1a98437146a54f46984a35886a38da1a9c451085a106422e88d111a648b41a9832d2a8654f4a7c8cd918f619a411887d103460e6a1a9c41908ba234c918888111a248b40958339019a0d4cb3887cd88321cf4216925906ce0da4128833105ce0ba43e6877b0ef259a23e6c419025625a43e68d312c52587c73f47cd858e58ac51a87cd2b7128d696185850c3254321a9d231110211444009637085a1064105925d0e7a58cc1a981632816492451a8cd286a71144400820b24b25a143bd877906a55a16400842d08a2082c92e8b490b21257e20c895f08b95a0e31b924485972014165840ead0310b413287a506c959fe4c489952cfb570cb17564782c649229eec1b727b9257e325842d05a2234cb23888124624bac7f8923d101a02f436a895eacf701a4059567991a62204b3b44e5a8761392b3bcdd12c36337ab32c1012cc956e621692592b721882b3ac5691cc559ce2559186ace3058c9248cdeacdf1eb49be55b9866256e2b36c453021e502a92cc2650f4a0da230ad2591121173eb2a84ab0c2a173ab33ccfd2c3631eab2ec1b329f959562b484ab0aa9257e3a1883f12be1d7ab23c8d311a20804a7c963d86462322777c1151ddd58de106832f2495164610584531002492c19782c70cf60434b2087e12c66334c2c8823e99a7049c669563384c606341b448cfaa4e233c9cf5573831e55cab18c8b1110958a665b8ff11c49589e33d923aac3306040c78028ac1f19b496e551fa4ae117298fc42f263d52269178232a73f191c3ae9630901f16949dd47e5ab3e08ea3c7c1d5047518be024939e859f1e443d3880b0c8639ea10ec7632c31033610e8e851c1658cc066878f0c5e03343e887e50fc2203c167440988060fd42049424a78b09fc04f82c0a73b31a40d78c0c99db100c1fa836499a70494014480f8832139471b8493086a117446992312c6e190c406874f101d0b3e3e887c70f9a0334167487d824e09fc185481f847649540ea42cf883213943108e37059e140c21a874d08ba1d3cb23478f88a2106496196410cb633b4196839904fa0c82317c0cd257a043441396530cb63744569922d11a2574430386588a330cc43c7421d9d0a382cb1980cd043a14643a785fd0c0e37446699667065a337c104887c8a333a1470596330a32) (q (ReplayFast.packedGroup 6 0x318e71b83af1b05303644980cd089e0c4c6c18c6f010a5a6a449c427019a113c23682a1025656344499245287654fc30c9233263a1fc4b834893854238dc7428e7f29b6265cb1842cfac52115a0ebd711008a0d8a066c0cd03ae224c1df82ce912703342248893181a09f48134c0d83ae0b3a449ce85019a11240eb812b05420c8413e88928cb3108c43f88d12c365bbc66141d7819a112421383bd08da20b432c8427019a0ef42248313065a075c3b08e8511275af46984761841204ac141929f2d5a419c7514659884e03341de844908da0c4c19682a1092e20b40eb449783125294a9f41d7819a0ef4224832d054234c4742929b2c6103360eb80cd069f0f4c167c2a102560c82161d2572ba1075e1e880cd9c6e34c43b09621085e08240668423092e224c0eb84511002080c21d8e5508ba25ec46888d3245a48c41678e730cae089423080c920d20b0c207834f0cb2451c169880d0c16190c96e8c6297fb196472a4761819a125c4498bfd1a610336449849703ae20441508339025636b4066876097fb10ecb84888d245a2204468961b17fa330c1d695d08ec304ac3b08c2b19fa36dc0d49047223a4d5c9744893ad92125e0eb8451084e5a7a0ebc1d7112631c46888d1b181a0eb424b4c719126075c41991791c6e0a843b08e431cae0eb46384e438876108cae188d12dde39524cfc45b245e32da449ce3703ae109cb69831304591fbe1d7911c845b31bc833822c86a71fbc9a141d785425b4ca1d81d706a636b4721875d10661dac8d541d7ada654fca1d818905420c4c7428d310256075c0d1843f0cde08c444688932462267c2fa972529b63684a938e24ae4b39bca938dca83af07fc303804103ae02cab69c2a12da55c8e311823eacbf597c01456b9841611240dc930d05f65ae494f506d852641b2b75cd832dd639cab90c2fd25795c7e3ae8e72ae3b04f42a48134addb0b3407693e4add7036c9cf8565120221bc3ad54f38f2253cab59c5fd0b095a6e1508dd11c6e337c63796b301ae068c0d6969b1cfe043cb7656b3854238dc6378d832cee0ebcb598882a0cf31bc0428d82845b360c698843b03525c243368115111e5b44116887b0aca0324b7590671ce55b4e6988e371ba25b4c66f4db79b6e30aab8dc66b2aa95c660d681a91a55419e32b8163044d08b609a906704595c5e0e3951a8dd31ba43b35715831e099c1b45713acce206ab88c3632dfe09b2b87c6ed0ecd5c3619687a50f420a1242ac80510a9084e06b94f904263a1473f899b07ce199c40d56d3ada6586ab85c1c7038200a2b1ec43b2c795c2621d964486f710f433795f906f608c2b0bc8032c2d5c1e024804b06d15c168279045051e410ab53d6a70082005c0815657821e595aab9c657085e55cab34c42f031e59a23b0c7611b595c0e20a845cae0321ec0f45661ac4210bc1048657287624a43b7966129d1591e225964696232c4458a8028ade7199c3dc94db0b1606b4079531f8f4e4c7aa52d6ff294a0d8a94dc66f087e4a6a997d527265e5bca94dd22d132e4a6aa99c44d2a655bfe1b186f106cd5bf62258398adf710bc0c783690096087ab7cc07903a958961969624a0d322bc83483eeadef0d94376881cadeb032493a56f381b61d7416e41e590f60792b78c10921655bbe21c845c842710841b2836704a6058c109553d905a0bfa834c3232a7a0b62109d06904255bb633c823eadd70ebc04281e4add320b4aa356e7a48e1172b72d24724795b8e22292329b6f021c6db56e18cf2072c11f56df85423742b18c87f2ced41a6b1882d8a0cb035cb4d505ba0ca416c14c9068adbb58d48239159052a45c2b6dc1ff0bea0762b6cc86b02795b5e33d9252adab161c8ce41a18b1619a40d056d388765a1a43cc87903d95b3632296ccada310ec9ec494d92b22532b67c645082e5b360b78214ad970a3c8ac56c986a63952b63c1bd2a355b1635d86c10ef95b0e00a802703315b06222846cad7f04b485556bd8cde10fc19683992d6a530e3d681a329855aee31280eb018d3fc62128ff08f931094924459b8b361f243d08518858b0b1441e56b98c4e08fab5bd16906ee45e2150c2a1061e3952845c4c721155ad61968396ad6721ec0f556b1847601c491956af885a063c07d821ead5b02bcb538043043d5aae4c4899729b55aa6311823aad4f0104057544d85325132b52c04101611f363e6906cad473f34804829d1d8d5a7e416846cad3b167c31a569ba5d6219c09a522b8cd210fca6d81af24555a36b46829705224512b46d0450516410ab1ad63505260a448275635a2c20a74822556d869e103a9c7c8bf10fd41e614c9144a04f0cb43e8839898835a7c5a5c06b03a92a06223846c94ff01b49c04a0980860da2150c45505410d2e228968c85ff1f449be42a194120f4c1508a09102220cc17f8353078610e420c83a308b6235c43588d324622204468922d1b0631bc71b8085196e34c47c0844f041210b41a54a09861a0bfc104835316963104540873d14120edc53f4b4b8542204424bc83322f10a8615083d305420d4c17f83a308be235c43588d32462220420c8209085a360c6378e85010a2004228834ba4960d2cb328e730c8e20343a7963485430c3417f820906a60a844ca88db092e117a150c35305fe0824150849798822a04926873d10022d2a150c35305fe) (ReplayFast.packedGroup 6 0x58d4b2d9659043a224c3644caba1aa5ad465596532c62115ab2dc12b0b0a59d4b2d56358256160c991965a9c2b36b43d1878d08a2033416c8d1b26fa208c17e83010ef21dec70a8ddf218e540e08a8d309c2b36b49be9563019a0e641ce8251066a0ccc70a82892a060b9cb5f96350dce1b2400a826ead7f431cb5f9046aa075a348ac9147051a411c70ac06b03ea074268dcdad0f461e342289563019a1eb43e88ddf09ca38dca818deb1ca2385468d478d861e0b6219bc15d0f1a0cda70ac3250876385216cc7a3051203346d68cdf1c163744ae884e505b15a2632b81872e9559960da8c2a8fcb19e43f255a5808207fa6d6cdad1d090b3e209843707620b3a924c4312cc936b60668e0b1b5a4924095973ea4931e8cba895a52e9a033472a8cdf2d1210e4209845d07625bac325972511a639ec440923124924bac406880b25d2058c064874f0f2217a410996cb0936126471b826f079a470ab44ce5519be39cc21c84132d115d466d6812b2e7e5d42afec655086203ecafe5751ae9a39546378cdf0c96568a94ad2952dc15d361878dad9b5a5694095845506415746ba88d82a99b5334a9a933b0db253141094dad9b5a5d34ae88e54aea309546e855d1aea23744ad280cd04aa574406492752e3d5d46ad28d82ae9f0a5c09e574dab4a1e8c0668cdf1ba2035c12a95d1a1724cec8ab55c3a61a0becaca55a59d0a5694ae180cd2ba2570cad280cd1c1638dc209906711a2234c4cb92312d96033470595130bd239eaba5c0fd04415a6e1999742ab4b0f2cae1917908aa033470595a508265a6cb77573fa44a5cfab4dc8d32462544cb4d55d1aba2382aba4c41910194bd638d92f4ae8f05c49285745911e2304b1fc325075258faba1c3cb2bc10d1e1d48346ae8317cc2c354c3889209f421f866f2bc2530c1cc571f8ed646acb25d71f1ba1568e1d9964b29cd0e06192843520ce568c1c0573f8b064c8c8ce4cab8826105c6555503aca603347058d311cfe38dcb228325074a06bca8152e9a5d2492246ec3a511b95ce6329853b2e7214e2b9ec6ed0ec95cee3e88828ae7312442c2573787520e0ab9ac82d29e15cce0b185baae6348b4a7547a38f46360ab97c43f2c5158c6b1888d0933f10fc4cf572d866a0e62b89c4392e250dfe192837eae5716148ce437f874a0dfab94c4ab23c51df635e86c30ef949ae3cd864302e249aa3d1c30d0f455c9e20b9688ae4b4a7c4439512add71094b75571d87664ef4a735701929a1d7ab75c99b134258be725962eab4b569470556e189fe15942ac56df835a4c6ab69c33307354f6e23993daad973a14a6d8e7ead930f2c1cc56bd8b0642bab5cc17721415ad608a8d1aad3f0454ad6569b8bfe39eaad2d5a51ca9306eaca8c1aad271134b4956858e221b22b3cc3f3073559de22596e0acbf09f493153db80ce4f6c13b54ef822a53ba3d1c7a319bd58ee22687d12c3f20b441247a39ba21e8cb0f96852c3558c69168d312e1238dab0fcd832b870c4c72a538dae02220a725c425271930ae19995e08f47360caa68cdf1b5a570c6158e4b0f4557461d28e369c9738dc1d28e548f4738dc6e88325084a586c44188811172234c3d195d10bfe392aae8c4352ba130ae2128e551c6e36b41d2906724ae30aaaf4c307081d570e1e595c3037257a43e8955cabd310947428e552dde234c440961b1ba1570e72a8dad18562204469845f2b4b0ecc637554d8626360a98dc43d0f724c6ca6d55018ee21eb440b54eb887e5912a24c6e704dd4f7e17993de85b3586c44288b110fe48b406b842505b20f9cb228d30a71b22049189249068248f29abc58522992376ad288dc8f4705dcaa6479f8f461e7c6384c2b8c9630aa974c34324794a7e20e864502ee0852834c64b02ee548a833c43508b530aea73961b18553bce02181969caf10ecb0f4e4380a6512270ac1af0cd20e0ca8082309bbf390c6ef83b11c29390e1d383ab1bd536de0088019015d36b60668e0a9a230084009810499fb5b2c8b842db882a0b6a661cef306d531c63bc963a98c7071c7e0422d845a38da606c00d03312ff6970971094bb0d9c02783649127045452e47d5802e003408346598cde10fc118434f887e57a2066c0cd069e0f4406642a1889e3032109c6530a7618ac2dd40cd819a1f54109940d089e0bec81342138542084c3ea832d019a5c5cacc844f041604ac4198f81064209f4af0839903821eb46e88e550cb210bcb34925d081e0b345a480288cb33a1473f86590872199ca7547d584260334227820b0faa200433d940d047a08ecb648893085e0bd4180840f12d20cbc0ea489384265b241508e5518de38dcb3c92188fab084c41991792d922ff23b0c42f092d084e066844f0416109c449832d042620049c6940c84270a8421380cd089e0c4c449832d04162154b5c971708da084c3b096b5073207043f087d5103a5bec3be86b30d6a334cb2f4213884e0334227831311260cb4b5c96df18de360c04282a1168a082c42a9599169259dc66f970d110a035c109886b2e39224e21380cd089e11b44168892981b5ab40938cc29127303421380cd089e224cb6f8c6f18e20cbc12883131692419cb758c63208e24a4b308cd3198701ac11b4c71884e033422783130416303444996df18de318c7a9925d081e0bd45a490672dd608dc823806b2cc1))) (q (ReplayFast.packedGroup 6 0x5f6475d88711d790eee37b82b505120eec75d936d1d790eee35686f703c22664beb83baafb71f9c7f657d9856a0a240f084cf07765ef419c86d8afaf0ce40158270a5773a7c79e8f41099e4aeabeacec51fd613247ed57d39d523e7c2648f9cafa33ca49a89016af9f1bcc9ff57cd8d9e1c9abe5c4c71ebd5f26be484cb09a23f3abe4cfdf098e3f42be3c71b0bc21f7abe2c5db29755f0e73185631cb5516e273945aaf832014401824b08f21bcc36457bf8dfa1bfc7cf57bd9fc63f4c2648ebaaf771b443678fd8af7301b402282a701655ede3ae8be0ab7f1b44adf57b58856087abd9c3411085254e32989530b755ec61ac933aaf5f1bfc97f57adae0a0a6c14a9144af5705bc9c696cca4cb113c11d926524655ea621b866325ad0d2e400834aa1b304542b590d8a47f2364489923eadd3114cb7457a782de1f24bd2c90727cd587e223961eaf4719d4222823a84b700ec36e825aabe313d4af8539580d6010c9ca57a182561602461c8c310b95e7e07c8536af3b05142c255ed806257b2b28c2e7288d4c2e17396508e171c2c985579ba3ce154486e57998686441abcbd14722b20a348235795807e096abc9c45304755e461d583ad182d555621c86672aaa5b22ae8d5d11c155e3e0a5919caf1b10ac3bd578baf162f642b68be0af1715cc2b88e5a871f0e3c70552c58cc24b12606c01918195e266b58c1d010e2e729dfd3bf0d051f9622287e4af0f06a421d91cc91c31f244708230af0b539c47093d6af070c94b6f5781889e19eca06823b0366334abbfd2d30d115df638884b896e756645b9577b8c7e2deaa8ed5130f365472bbcc41d042908d621f8234ad83236c22f50278786409a43ec44f10f93e6614d8f988edf08243b747a988761ea2b32c3c92cc9597621596c082ff05fcb2e55d7885e575a7c1c03b1f05568620e95a0aeef00c48a6489f80ce227a9eac07127a9551603c9544aeeb15b4344576d882e5db2963c661258e1a12bb9c36527da0d8abb8c42310155dbe21082168deb099c37a576da77a085abb5c6610cc6197469757698b6a0d9abb3c8872a4d5d9621b93d6aec701dc9935761802e0034081509fa13e1a1abafc71f0d915d763d2975c82f305e4250575d84ca1bd2badc66125ad5d6620b92d6aeaf108410a52c5a58a1a1abaac3fb07e20d92ba9c43925ad5d46969845eae9b007c0088106ae97145c857574582b60662b88c4fb08f2124c36452c988724b22a00c011065e0614b884d7d885e35f22ccc59928015cfe04381eaac4b082cb12571983320da2b77c0ff02f214dab73d61908c15b2e20b8216ad931064b7756bfae0e4c72b5ad3ad24de3aaa371c6e30dce0d92b4ed65309415a2e37284a4aceb10e4870565ba9b6384a666c63f0c7618e4666417980a605e2b00c4212c014e1e3309386aca710bc0c7804d043d5926197840706625a72b21c42f12be0d9c1b2824b2c3158d632b8532ac63092c12682c0abd310d496a55d58cc62144117550381ea00a2a00c32f28014fa637693e885c3198c170822ea83710dc22e4cfd99fa451a9ced64108a64ec411d5345a28e0b5c8b946eb8dd6127a863d0c722de04bc8555021a0424d14857812d20994d16097813120394c8e03780450165427e4458230a043432c84f81332041473633182e1046146fe1aa9642a36f2004196941aa0bf1974342505ba0be46fc8db828f0536416a8dfd05f053a0a4c82d51b7a0ba0a548db505fa0be46fc145829720b546fe8e6828d20e9417e8df91b90522417a0bcc42d009a01440bc52cb8d72167a8ddc42f0412174e92e85d3081d438620c96e72d2d436e07c90d6a1b3198c21b8687111608ca860d0010465385630d816087c3198c21b83e09bbf021c2b984d89b5b19742e34d1b802e5922655c75d084646ea540c655298d16261f88824871f360c1da8c6e866b16242f142cf93365502116c0cd071e08b419a8e551a620b3c7054335866a360a411c1bd05060e723bcd33b298a087a116c779104608742158335071e0f641164823878e1de23c6c43b2e891dee32a82248ef336b410e842b15010cd66d684510ef6208c18082fd2ac60cd41c78e372a060e3c3c683db0c0e04ac2c296750ef11e360e98cab21811dee0668dad08a2558c19a8313071e1eb471b877b0f191de6870877921b51dee69881af1cfd1de61bb90d8866b36b43e883cb2aba4af410e838f25be4d1422682fd204e5b240ae825107e60cd43bc81f108c11de63bd877903a2118400e800d1d6a067439b879f0ffd32aeb8c939c98ab377c6aa8d47074a357246ec3d32d15224e07d8187043d1e8e22982ff2ac607523c6ce371caa106472a8e0b0e8f10d446e438f89ca36b219bd37d08565b04229867b04760e3ca06810d0412200419b95e885cb36dc5a542d9808a02ba10ec0cd1b5a1e342288e150746139468d8823060232ac3d18dad08a2346c411877b0ef20bf441286290c4a186470a84e52ac60b64163880106de0f344498735043a0b9417382e9081e0cd462a87470dce18823a3c4c31b5a204409587470b064c8c8cd91992682465262ad47d0de2575210ecdad08a2558c70a84e51a36208c17e83cd0e6a1dec3bc830118aa087419a92ca8e6b0944012801b03a20e8210ec7a311260b6410e87350c4131563fa8e1491270a2409580b718aa1614b3a904c843b) (q (ReplayFast.packedGroup 6 0x4ec497a860704c2067212fc4d50da2100420387ad0df60e64395894b129249fc49e930f1f3e3ebc03c8d1f1e32176ca5a409389aa1b440198289100a200c3788f1b0df61cac4a5894912a249fc49e885926f64bc498785a10a121eac12f825d06c21db478c8fab03c612ec04880931daa015c095931d1ded3c6e37884d50da220143188803081a189c30f824b1e3611ec36492f50dee1cac4a5895124fe21649bd8cc30b420d843d54f1b8fc63faa661cfb11e52016c0f18eec913f2014318840d0c4e187c7ed8fcf08f64bd238acf1b1e6a133c02e86f31ea60a24401889f19861c547d785b50f560d847c38f188e2b5f0438a8fb10dee1b3c9d4877f129625b479d947b09d63e8c2a383011ded3cee2d085b70f3a0d0478c4cc389525f0439187211f5a1f8c7d786cf0a8a3e8c275947328f63b542db802d29163c6244fcf351e365f047a980031e761c542ee87e32f821bdc14483f9080e227c66186d905d20b9c90b934f26be076c2a28fbea6bf133c02e809110b225449d495e720194d3e016802f1d95485e808948d1e493efe2678fbf2752446ea1889489f7f3fe479384eb03c6315a44fc4cf2f821bdc0ab81f10b6e51ec2758fbf1fee3fe42a886cf1e0201c444f4fbf899e3efc4a493a90a8a40427dfc93d10ba151c1b7854503aa01c47854f3b9e363cd4267805d2f821bdc7a982891e763efc80b8ed927513efe37988030b6a1eac1b08f291f0f00bc0f1935f0d393cee267805d13061b343678ee9201a0c3436c959b06723c8c0f1897c9e6b3c6c15a8f5300063aa40338f350b6a51ec26187e3242e3b1279ac0672f820ad414483f9080e3b0c3678f3528f616842db8e9d19860d0436c83191e763b1404a877f27453cee40087ad0bba37b470695551c0d3cd603384c309d6260c75b8ec50a8a1c5476045b980a616e278dd7c10dee1bcc23c82b51ea60a244028631081a189c30f824b1e363aa475992f51d8a0ddc7748ebd10e209d64a4893d04e93c6e79a8f1b1dd23f9278dcf351ea6189c379824b08f2187c4028631081a4bd41fc84072f9e1374a3d85b519861b641748fab1e3646a279ac00312821b341448f532f821bdc7cf8f332fb63faa799d365261d3c6e79189392019250603c85db09ba4a6215bc02d0266023a001c2b50512200c2008801080e0e5c15b80031d5a3e6c7e18f350dfe25047e58f1b1e663ed49d68f3b07763ee279dc6ff00b625244a8893d25de216442e84b3035a3bb2799c2b51d5a0adc7e18f1b0dfe016c14488050c621034313861f049611e437997c125ea1c547dc8fc71e6625244a8893d25de216442e84b3035a151488d8fbf28e63b5a799c2b51d5a0adc7e18f1b05123ccc3f18fc89e671bfc9d44f1b89aa133c7da8fb90e365f024a0c2b500063ab47cd805b1e6a0adc7e1828907f2101c9b388a5127a21644a489411e36130c26a84cf1f6a3ee4be786d92ed251ea78dd5c71f92566c78d802f28ed250615b80031f863e6c1448f3526ce24f44a486ff05d221c47e244bb805a1b34add42718a2e4bc2001c2b7056a0a240018f3b1e663ea479e805b0e124c3c0f088a510b23e1c7e980330122130cbde897d067212ec186956704e2401435694a9128112ee006804f1e4212ec9a74f87856e3ea40f0830d0db20ce44be4f3380063cec2038401072e3ba4a018f331f560de40f086cd1f0e310c26184d51f3a521e2ff947aa8071bec79d8289261e24f44a4887126d33ba47b752bb9f463e747cf852b1f553e1e7c3903980b6260a7c3cf3306f2078470f860718853ba64028ee89e8720144008f869e770adc15a8ebb1d523a7c1449367127a252403186ff056a485c39384c30da21b3c7578ec31e2316d4a3d4ee985d25c3a001c2b7080e10041cb82b50512200c40080031dd20eec7624ee9900620047748fb107771c6c1dd4ee980b624b437b871b200e3d0c47581e1114a24f442c89491dda3f6c77484c328f616dc2da97d09ddb1354a43492d80b611ec40288031002092cbe086c90d9624b477683bb1da63d0a776c80310023bb2496c803100224b4776c3bb200d24b6401880109aa3f6c1ddc5d90fbd000e15b840708020e5c15a8289100620041dd97c100065f54be997bd0fbe5efc2de892d099e13547e7492d856a5f647594003a07224b40018ebb1d52500c7574003925a000c776492d9006200479e8f431e723cdcbdf87df0b7a12cc9b495be80070dd40f08003125a23ac7f140039006200445188a510ee216400180910b7a00cc3ef8fda9ddb3ea47998f9f1f3a078436894ac87770ad481c82b705121bdc1dd8fa91d523ccc7cf8fb1099e1c547d68eed10b225449d487e31f5d3bb60f084cf2236024476a80331f3a1514a398fa287771bdc15a9039056e0a241dd8715200e3b147a18feb099e23ac0f088a5127a21644a48ee9a23602449d48ee9005e405c173959b1e510eee15a9039056e0a2439083bb06ea3a7c7448f3d1e723d0426785511dda4aec4a5894912a249fc97788590e1619942a2854b1e760514bee8f3700a65f7c788911b1d9a0304173852d020d3c460f185b71e215f7e275947aafbb133c3688033091a4bc42c5891ba49e190448d57d989860ad41448ebb1d3e131c9a78eaf1d3a5f5e2db947a87770a2437b93b9127a252445188c70d5a0adc15a88052fb64aec18687670776) (ReplayFast.packedGroup 6 0x13e47f1489f81ce01ac0048f3900da3e7c0348eff012e000c3138401080e218642381fd1f71211e11f83a305260dd41cb8b93022a338a295c0e703b60ce4035806d0a56131c43083a31186227c1fc8407108e3cda461c3f9080e3e74423c1f9108d227e1ba8293118521861fc840703fa07e47da8847a5ee0d9a295cf6909f3039c03680690986102c20086e712860c2a073c0450012000c07386b304de130c05a83f9080e4eb43f98f692f9611e47ac42799fa613147f940e78006130c02280b304f2007c05a83f9080e092c9d381fd09f2039ca52826889f3000c02284c30c62102c059940304f3000c02284c3080e18b41258278881b09149ed427980524d749d3816080133a7c7ac84c300124e8c001804500de02d41fc84071c864bdc9d640099d3e4c74261800304f23f4c955947b1d320eec7ff80090daa16d480243bb800618c430f8e992ca214e2004c279263a3a7c7e986f30986259c770802d2f821c5c801852b1ffe1cfc001944704963c747d482450c4e11ec30f88050c62103497a900728f6168495585090dee390c19c82d12f9e16d479090050efe1e744b58975000e20dc42380870011001e4b5896f106e218400380e284f33a7c26184d704f20eec14e829509f24a2c7ce44f988f612a400188050c621034313861f0496014ca2386f31c865f04955947b05a23c7497a83390e2e14242d092bb1f363ec47d6947d27163ebc4ad877f09f11c9e03d95bc877711ec2548003100a18c420686270c3e092c1dd94470de6390cbe092ab28f60b4478e92f506721bdc38b85090b42227c3938ff7202616d4808877f0f3a25ac49e936725463d02393d7c10dee1c9c95585090006511c168894b1292255c49e938b0006330c74c8ff49987189c23d824b0c3e2014318840d0de64bd429591a926ce4a8c79f489fa5763eb439f970110e10eee0018fd1113e3f641dd8f9d273201ec92f836f256a16f42ec8fd71fb61be49e043bb8dfe016c3938949127a4ee41b792a307763cdc1be8fda913f11ec25488051006092c37887f51e3a1b2444f8fb51f3a1bdc79942799d3e12a426186cd04f2000c721947b0f4e330a9d1ce9f263a130c0018ebb1d5e390ca3d93a30d9e1e9c76153a39d3e3abc261947b0b424aac28480031c860ce4a2382d128121a9c35485b51d861e744b789590ebe4e8aa04c24b1d3e3abc3798f1d1d525f0438b8ec10c4e11ec30f88050c62103497a8ec5048a130ca3d85a12f821bdc0018e43067216d4761877f0f3a25ac41b873f27473a6475e4e9f88f6201420588030802092c9d18f1d0d921c5c74f807506153a7e9af84d504964e8c78e84c309a2502475482451006201423d86c90e2e3b04313861f0c62103497a8ec51d6e1bdc36884710006100420392a325323a7c1d085bd06fa355c1498ead0fea3b0c3bf87c312f224fc39f94539dd23af2a04c24b08f6000c2058631080e18b4022932304da4d749d381610052039ca01c143018d4eb69d381fd06cd4e8e9af84d509864dc637886ed0da211c4200840728a6015403c807b00de3a7c7548ebd1d861bfc7a18ec10e7e4dc476287ed072e0eea9b8c2450efe0df435588a704f54d7e7b4931d84961b9c04943bb900620041dd4fe9a73256d492f4fbf80b207847764f87a4de347a79dd0051fa6401c7908f358efe5eca794c033283d3c76402880308f65d7a38ec5dd0e393a36a3d85b72ed13a1e40288010e31000e1518002931b263401984cf0dfa078c74395bf1296252493f92ef1d1a3aacae786410b1616ac27f866528b13c6eadf8f19a4de3a3238ec80310021c741ca87de9def1fb47d84ed9898e347a746c6d109aa4dea001c2b30005330e36686cf201a3fe42958fe884bf1fb480342078bd20752001c20700063da2103c73304961b9c049825f1ea620144018401080e5f0436482071f3e1fac1cc8feb06ee2b6a103c20709921ce45814715a6e21c2a103c2070fd63f6a103c2071f39097e0018f53056a092c75d86e70e66201440186c904be1fac762425f9d52081e20084070f5a0ddc1cc8ada81272014401847b2d09000e7a98003056a0a2438a80931d523abc37f86d1040e3acc12f800100c23a6c39386ff129649fc15a8cc325463ada661c2b505124d649738e970bc314242e5c04b05ce12ee0a0931c84bf0ad41038eb30dfe0a24401880104be252449e809527723b141b797c684bf1b4437f82890e4d081e14495bf00ce1bfc76c40938e2a3d4c00181a30512024c23986fd00ba133c7ac80330da256fc4a5894912a249fc49e92ef26f64bc425986410b1613fc33282051212212c2e5930f1e9d081610282071d1a091442040938e2a3d4c00182890496024c7ce8fcf00b6097c987893d129212ec26b92a31fa112ee37f936d04f33ba47ea425f9f9e200c4008fdb113e178438d93b10d961f7c261940881273d4c00182890da21354049825f04f249fc4a5872b29565efc2608fb084f30a240018f530126097c26a86d126f6168413c885912a21caca5586a11f5e12ecbd98f1884f30a240018f530126097c26a8ef7198609e47d78d1f1e3109e626a86d11006200402d82791dda0dbc0f197c71e393bde36884d526f6168414480031ea6024c12f81570976016c13c8eed06de076c7af85db2df112ee0ab804f100a18c420686270c3e092c7cf8fb108f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f32463c8ed0a9613d476342058dfa0024395894925de252c93f89511eb2017442c84731f7e231c0198e890e3a08122a5c8ed09ea1c6413386cf091a079400487e71d2a3f6c7e5854b1d8a56fc48dc94b1292254493f92ef10b2231a476c267091a079400480031f0235ac3f3854b9f960a741498ec50a963ec238cc7191eed231e37e803326f63efcae792f10b16199427f891a8e33079438c489f80ba00bc0f180908e331f8c7be454b89ea0534bdc448d83ca1fb47be43b99aca1e6c6a041f7808a0d640fb8db703390e26004872483e7152c45a41e58012201440081e503e60e241dc8fd70fe21fecbdd871911d90ee60f987fb071207940048f7105fa3d4c36888131e9d0e261dc81f303ca1eb427c84a90012000c3138401080e18b480187fb1f86227c2468f3d0bc60e6c1c4489f9f861eb420084071d763a1c7d4881587320a4497643b983e607943d684f90006100440084070d321fc427a88330ff617f422a88152006401475d8fc31d0e3ea41cc8291113e0ddc4518d51118e1e6c1dc481583ca205440288010e323dc240ac1f30fe25eec3fd84f500122054476cf9d10263ed240acf4f10263ab429e8295127a2524adf481380ce260a404c7ad00060fe431384010c3e2004203824b150e361c6c18c1d1afe35ecbd387b9191a355c23083990736013c03b9265264d1ebe09586010a12160a246c04509ea4d720f9c1e509f2402480a8fdd1dd2403c400926703e508d60fe852a83e71b440048003046a511477585171d56237c93f92ef129624dc9968f45091a07cc17e8fb283e70a4c14a8fcd1d8e05340f9448d900a200c00a8045260a3b1c14a8fb2846b000c015803904da0b9c77541e589f207943568267046a1c1c3d6800900061234bdd87ff0e4a252c93f874520323f7476c8f2a8e8b013ca38448d895213e40f286ad04ce08d43d687710e421c1c0048003100a1e44a4b87f51fba3cac7e686d1007a1c944a5894924fe4bbc97889370a123d143b28077201e145c77595f12d462634763423584ce1eb43b884f90952079439087070abe0024001862710021a643f888330ff65eec774872512924bbc49b8551091a398c732863d10261a04497922d046a348417d96e2891b1c1cbdd87251292157c23984f50be612343a2873f10120a747e487af1f69202639f87072f761c944a484731d863abc3d7c77f12b620da3a2cfc5053a3af2246c70708e620046c38d83150635fc409863d0d0216fc3d7892f106e1cfc3a28e911169099e27c8f6883cb13e400188051006092c0f286c9002a09b4133848d0fe24022246c70708e60024400848d0d9a201a246c7f50006525c004848d28a63ba41738fd51f8a3c8c9a786d11f6d123627a8b0284cf000c1258803100a1b2400a826f1d6a1c1c27c847300120fe4400840704ce5eec403848d10120d9caee94529013002458184f50ff63b1a246c801001211cc38397bb100e000c2468a87052a1fec1e193811f65201e4a185f3160512360018ee91f8a0a74543426780060054137833904da00247e990050efe210c7908027002a00241fc861f1606181c2fe819905ce08920f2c4f90de21bb435986cb0e0e00241fc861f049607947ff8fd5201a1c944a5894924fe4bbc76c89370aa23c8c79f8f07009e07c40ab8071005203047718039091a168411292e083cb13e437886cb0e0e11cc004873f03ca3f4c7ec87250efe252c49f82450aa23e7417d8efc83cb1cfc27c86f10d661b2c38387ad0abe12a4239800900060fe43138801080e18b412588070b7a178c0f286990ff617cc2f485f515fa399472e8e631026190c34089312462544c6f9826704ca5bfc5fe8db90eba5dc472d96130ede23b4b0c8055096507960d187ad100217cc2f485f50bde1ffc7328d6b1cba398c62b83a32932204c32186811f66402480c8933052a16940f248078e7e1bc435986cb0e0e1eb427c855f08e60024001824b12c23a3c802877f12de204c40a90090d321fec7e18f3b009e25d4476893f048e09245a188071012578c3404975926e154479e8f0500e207c40ab8cd3264d25be3bf88011cca2d3c6c38607127e31cc4bc90090f7e1fec1d78fc292c31cfc38384730e4a2524977896112b620dc3bf896f0f5e1dda4b7ce612b9e13d4761495b8e0e1c944a5927f000a2bf475586010a121d742c18311152d250e39f89a516aa2cf43d78c7a89f313cc27c489f85224c3a27cc4f90c62160227cc14500061b9c9d782799ee2154477840e78e621b22004c2790012000c72184c328f613b427c400981ce0024430cf5f1d4613247ac4631800618c430f8ee9261614ea423c0030c62187c29a82ef0a6513e61fc84070f4e57d213ccf6901ce09e42678ea284f300247af40e78012130c001804501ce13e4a248e4304f23f8cbe4852b00da01ac79c8f9f00d23bfc3138401080e025c43042798012000c27c8e43008a512413c80e700d201ac036814d108e131c7b448478986189c20084071fa63e7477e8f3726ee211c7da44f981ce01a400484c309f2227c46182790dce250c4ad84c51e0215447fb495b9dfa15447eb48c387764aaa13cd7c904f1227e27c8009113e1b9c37997c91fc5227e004838709f2011426180030c62187c13682e70a724aacbe48fe30fee3fb227cc4f90006130c295c14d016d13e6004852b113e) (q (ReplayFast.packedGroup 6 0xc1258803100a1b9c3648015289e00047e782911f3e18c417d94451dfe3b741888517025a27121dcc009000657cc7dc8401080e1c3c3898feb102a3e7a1c6d35f071300041c4838d1f9e3d0c7eb438d87123d941c683b8895301ac93643b980023d7c1dc8f431d810ee627193c91ee10e367b28001071a0ee43fd8fec877300047dc829d1fda00240018d6b0d3217cc3f385fd0c0e20247f5438d87123d949b4800900060ee43fa8f43202200cc23886cd10020e347d682450dfe0a5402d95e71296252493f893d09c21fb475593b91ada404c3a887b6871b4e641b7838d20261bec3bf8725129225dc27087c30b7a497a242c29500b65eba1dcc3891eca4da43668f4309c21c8c00480030802101c7e3829d077221cc7f483971e823eb46a6837912590ee638f871b1f5a40e480943899eca0e2415c84a90df2002400183b909c23d4c14e8d6a87734da4366800928223abc9b486cd0012000c93f81fb1d2e0ee4a224389857212a437c93690d9a002400183891296252493f893d0fea121427c8eaf1d8607ec68f8e971d3a0b9cbd844f9a6d21dc493f86cd0012102c200830b0a7a3e740fd80331daa17847554389a6d21b341c444a9829a13d4246c0450ee2000c20584012f7259ec1854487800609c2242c71f00f64aca1dcc4e126e10ae60008f5e84e3138c0a6932284cf3efc79f42058df61c920fbc1f71a6e29ac3a8883683ef1d4c3ae8a77106d07963688d1f108649fc350941081cf239c0fd400184ce201440080012ba607dc07385110a26079442380991dc6172c1dc40e78002039c180820481cf079442384a90012000c72d84fb008a039c03481432845039e00080031002499ca22854701ce3b22102c5471e09039e0fb80090dfa504a000c54503ca07dc4238009100a200c12580992016144400090030dce2c6c0738e5a800307dc2a281e5108e026480585110a8e3c2c39181e5095200244238e5b09f6000410282fb1f8e0a4c7d64205808a07f44a241f783ca3f442a285471fae0c0477e400180023d62032d2ef127a11cc122885d0e161ecc3dc88370ea235da000c1e5108e002400188051006092c0fb80650dce000428882711ac50006032800103ca000c3f981630c3e18b42dd8ff90b4a35ea032c1f7000200f40b181e5108e0024001861f0c5a019437885bb040a1bf415c880f1ff10ae6a0f926f257d08167f990050a2216946b7406583ee0794423800300ca08147f9406583ee0794423800300ca08162888d7480cb07dc36b81e50012000ca228edf00ca07ea0fbc1e5108e20140fb973d1fe907de00081e5108e081415c8485090e02640fb8ffe890f058c00183f90c3e032428982271ade32142d2817702de40146a18c1907aa1232242c00103ca211c15c8009276656fc7c3854a8573000c37887f3090a4ecc15c94451dc50ae640282b8890b20147ff82b985d21db2102c1e5108e00240018485000600242b185fd0bf235a2032d27f129656fa000c1e5108e0024001800104ce0194289848480cb099c0018205000207944238009090e000c032874506b21bb4a6282e71dc5019600194970a9613e42a185a1057217f403242b985723af478d8ffe8573002400182ef1d2e0ae4770454b800640341778ee68a871b4436d900489f307dc0048003090f1444242c5fd1ac50ae678c93b484e329ec07340018002099e0f28f6483f700e41384099900a5cf2000c20503ca211c00085110a2602640fbc0030dce511437388050eca3b8a04cc5130a22000c00481f701323594242848700ca07ec7708e9700ba56fc4a885b3293d07ee00182b880cb000c004939505723b5c77080651d990266288851303ee000ca4b804f03ca12a400484fb03f207ec04c92e1033236dc27c8ed71dce3b8476686db00cb0194769854504ce3b541848ee489f3000c177813f0773151c78340998a261444001804f013202bc034826705730bbc7b742678a8e3b2204cc003292e013c30f80990d66531c13641fb809e000c30f94c501720674a638db683ef000ca4b81e5095200243a283590dda53148068ee3077213ec0fd81f701ee02e2000c20503ca211c25480090006187c6b18d6f00020ae41ac81fb09f6531405c94c703ed000610281e5108e000c53d80091ac6525c02784a9100a200c12580010f36350c2f986010c0e35c46b98c192f4e321427c826709f513e63008d7314f602642b58b9681330fe430f80992c8603941124001840a000c0f288470c860024a4b88051d26123480280012e7a4032000c6d10dfa1ca44a5894924fe4bbca0f80010a8614fc259858b28b24942246cfc9000629ec40288030802101c12586e70d921c4c38783991f5e405c1bb8d4e84cf1b9c073420584ce08143fd8f2a84cf079478f861f0c5a16ec37887f304ce3c82137c0030a22144c79182ef1d95099e37e826726b23b2a133c003288908160f288471e3e081400182670fe63c849d994451d95099e0f28f1f09520024001880510060fe4203824b1e4e0d9c1dc826f002a011436484fb0a8a1c34792420580060fe430f84070c5a1bb437896ff1e463c9c2dd85111ade1e6c6a141e591da13d4133848d03ca081475682931d520bec74d82fd0aa23b02102c267091a0a7414a8f9b05f63bec17e85511f8d079627c854b091a1c643c887ff04ce1b3c0f288c7040a) (ReplayFast.packedGroup 6 0x1f222a1d7672b4d0d6e123824907dd0ae615c854306b60e7e1cf8f631eca1a3c8ce454b889e08ea1c4c427065a0ef4a7c42b986b6192c90e854b07120ae423c8931110248c424387c925d648f4af2816301921e443a78213165d152e15c854b1262220491892eb0a2e57922a5c35b0c9648721c4c35b0d120ae45818931090e1a8215ccb030bfa2cbc34a835b05722c0c3259725071215dc28a865f0d0e24c444095f70c0e284a1c4c35b1606192c100854b0cbe1a1c4978931110248c43e492eb247a57942d188b50a1e0e222a5c35b0a860ae62a582b908f21a4434b8f591eae494a362c1630f911a561ad854b88f245f21adcb03084a192c1ad854b0be6180430385fd166e282c594858b0d891a3e34a868f24a51b16b66816f0d4b220c48785a88a97192c2a585130c61152e325854b0c6324c4316454b8abe11e444092eb019248c4af2874f0a6e1a841c4d5f70c0e27fa1adcb0306b6157c318854b0712192c31689312462579423c888125d603243a785370d4317f4585454b8abe17dc2a58b0a87132ca458a8653071118c6581864b0d821aec35986c5090e24c430086210c5b197c34245e18872116a2a5c64f0711150e36086bb0d661b14310451593a603345594513884a22049188c8b25d513e62b18b1a891b15ac4da435b8a2614441ad4489910e5792243c88124621f242d2923c877722249b943b9900219cc929439f8d323dfc34c868d0d263e04929438988fa11e491485350e9e03241adca352bc90ae623c918484df1694247426789aa1b4448d425f89ae1b4401992f10f8a026211ace1d09a2239a102c17102da321a0fdcd45190605bc60841f780da4e9204cc0570262135c0474065885657fa004c6d703f500162a390d28007054c4c540018006000472183f9080e001404c84eb1d19001604c8001000a201423c88030de64c143fd90150012000c0008e4306b6014cae284eb0ff64aac2848065288e0b4480c900f0d9e13e2032c0012f8200143898f68800b1fb400180011c860d6c3fe8f69000a13ac3fd8065046a3b1a032c0030002390c1ad87ed0ffa3da400287fb1f661ff47b48003000213ac00482951ad5001600180011d320014be086f71c860ce400488011ff23e8c46183bb1fea3fec367877f09de13742538eb71fbe168414a879d00ca25aa0f2c42510da579204cc0010776129c2fe88c2800b157c0008005077657ba002c55f1186000615c80010e3e5202000c00505724c7400083890012092c04c8fd31f5200cc36b8511048a016c97888df11d2216c0f2808f05223f0c3fa900504be400c102870503ed097e23d88051006200438b92670d9108167828549200507de7e986d708e20c04801873f106e1dfc12f41e585724c7400083890abe211c09881331e0a172c7704099800a000400486cd013212147ce40998712001400080091e5249fc4a595e701320a747cd94150df63bda04cc009000200141c4940f1e51001615c931d08f600041c4855f108e00244028803049600142438fd51ffe00cc2898ee30132402c38b86c90de240340f28fab0dfe0a5402d85cb1e0e04c4a5941e5890e026417e900a8133121c7ea838905724c747ff824b01323eac78e86f1201a01ec00193990e3e00142898ee3009600241738269250e0ce42ed85d928aa0d640f24099890e0e240028fd50a263b8c15c931d1ffe0004019855f108e002414a93030b963c1a002c3890abe211c1dc82b9263a0e242af884703ee000401983890abe211c97388e924fe216c4a580990da20014004820529563eaa102c6d1000a0ae4000800904963c74378900d2b8e46a43f6871d04ce3f12002c0010712157c4238009053a02647e287ed040a46a2000c00500024c7475994b705a23f3c37383890abe211c004800304960264a228fe51dba1b5c28881fb11c62564402880327163f9c3868b1b0d9100160008f5f0712157c4238005073e026475e41e583ca09ba243c3890abe211c04c439f8712157c423839f077302647ea439f808a0e242af88470012000c200840709ce0e7c1dc848726ba4e642898f311c363d3c1be8f7c890f000c7b782ef1da107de04c8ffe800b00147b48f59008a000c200840703ee4e641dcc06f09ce0e7c05a935d03fa0e6a1c6c1fd016907de1c485110d9a3d3c37f8389001207dc47392e683ef00f401c806f0006139c9d39323028e3b2a002c38d08f60e242af88470012000c402880304963aec7608eaf0d9a1c5c23885110d921bc476184871d2e0ee4a0a894b129249fc4bb941f1a3e12240028e9d2c261a942468ea905ce4cec1ac8ead052607da246c717273201ec1b792870b7a17643e18ec487730ee475d44878d9a387493f894b0e4a0ee637f82fd1d510e361c48009071a3aec75786f907723a5c2438e1c87730e242af88470b96152474d438d87720e32243d27f090d0e361c68045000609b41738045000609b416886cd071200242468edb0a2a13e6b04894d27151236022800304da0b4437c86cd07120024288938b12ae121e4a59414871b0e247e9851107190ee603786ad27a50e361c4855f108e00242738e5a871300047b28389071a0ee47f184871d750ee600186e7263a3acc27b93af029a12347f3438d871200041c68fe307721fe47f643b980020ee439880011f721b9c9b48003100a200c12586c9150e))) (q (ReplayFast.packedGroup 6 0x1f4433b85e3034600542478027091a17a40ce87f10fee1fec2f988010cfe11e4588880f0c6e197c342892f245a26344c584f90afa43dc8cd916f22fa466434a8f34931b27044c6868b14c9203e23d847924a61184ae0880e962319dc226882913570fcc66446958d2a11ec23c917d230e131c8ca448f891a200435d86b3004e007400a848f07e20fdc2178b110fa20f0c47292b903a24b7c2f487f103322c541b4448f891a2704013801d091e26ac40086bb0d66009c00e8015089a1f441e188e525720cb40e885e90fe20d9c1b295cd162b09f4a254b11891a2704013801d1357073c59489aa891f123458883c3142600742468027039e2ca4247801d091a009c0e7912a962327042468027003a2c4422681cf1652284c00e8027039e123c58a4b2988f611fc33b87cf0bc52c56579911d075a2b6a588c48d004e0074ab181d111ca2b364e089aa957f13e44e749ab8cbe29945098abf245e26aa55fcaf324322b6a4d5d2dd135610dc55f49cf942629945798b3d0c7a21424e0c3170f891c3e23e84790abe1c3a4d5d2dd27ae2b323e2cb110f8a20b457947c58cfe26ac2c287c516222994331848d14262bcc4ed8447022a558c59e95ad245a17f449792d1165d26ae5328023003a04a44d581150f8a432a4d5c7c5162229942468027003a26ac4e08447105a558c0e889cf0356448a588ca6513b62b8e31e90d8956718fc20b97a894f718f4525c4192f51123624686070bea19fc23d84f90afa461c53d8b3c9463009c00e81d908f22cf45978a6516362b6c0d78483223d287e21d81af034124b62238a4a891b12344968a2d0c0e287c2b38b02945b048ca064a1f8bea287c01c8a30943f17fc516865f0d0624bc9168a651cae287c51d8683126222044978917245a17fc597858b253e2aec1e6848d0c0e239418b81a30d1617242558ae2943f00e450f4a2d8c7e18e45164a83a602043253bc47b08f229da246c48d150e2a0c229867b0c0e19fc2c2823b03ea2aca53bca77212a131c585c4cf21012ace4ed8b030ad62aca57ec43525b12ace2558a76950f1fdc3f5937c950717d459e4a4b905a5522246c023003a04a4303867f0b0a17d423d8b3d15061234b398a4a9507181c33f85850c0e276c23d81150ad6437c53dc4ab160529de23d847923ea12249034a6b875a447252cd4290d0528d63d1823a90f35b340b78878944b23f449a4a218f465e4a505c4ab0aa52146428976493ff4b4c22d495b8416256a4e9d5d91d41271634189072d9926d630c85ba934b114cab1498d807228824c2c63f1309262e104865724a525d632985ba92df06b4bd54961889606e4a34495b90025b5a48ad29f122a16aa4abc48321e525363cd90fc92871e6c8a9492d8d821acc23e84790cae03e429d94c70ecd246e08a90ce91db06a48734887884e221a474c4532b19239e32b955291cb0cb4226942091c745b482384cf22e1231e264904e918709f4aae87eb058121b620f886d2a25226e92b8214910f0cb41de83668c6322043184873865a0ef4220839690b7197c423c56325b5210e222953684bb0f4c12e8368902b241c344480f80722892404d059051a45a2401d68d2f2d1f162b589da8f6f1b04359847d08f214cc29a82eb0ecd1c7649892312a251c6622690268e1f14cc27c470b8ae21a1a382c6612a2d1bc6104865107711b9e58d875d15351b5e00e801501620c7c05a46a1888a527234bc7e102191a46227958c8a2b1864230448f95b606a40d68a58890f198c21d909e873f06ac87342bb807228ea15cc44f246508763288a3a82931804581847b029100e623d82b9007205260a482bb043a3d74262839e857711ec7af84c705763da210ec68f0d220e7a0a4c4791eb246147ab868e80730ae4261847b003a005423c8697057600e48bd917d22fe133c82486d708f200e423d917b05721a5c15d917f02921a2449888810f92133c82484c322fa48c491e821d03fa45ac0fa911f26a20aac8ad421d803a00543734149807211e423d917b05721a5c15d917f099e41248be8149029a14520a4c03908f211ec8bd82b9057645fc267904904220ce4b928b29043a0524879421d804e00540fc8196829305b42ff8a0a80730ae434b82bb0986007435084c9098e465482786f122e200e4064814925d64e6c440888921f224c44ca8689247a0d0428a403985721a8426386970576130c8ca84c9209e1bc48b88027003a005401190b100721c14385939b26a602c487c912503b6054c24389310d1214544e98b112e4a08745944487890e392c472848e8e170ae434b82bb0d42131c264904f029a4652247d231090e48f436d848e8e0b1b0435985090a2e1d948cf46f1803a00540fe86e7829a02c2350c2b9098611ec34b9187057646248c984d5209611ec00e80150fce1fec3f8919122da463c35086d7829a02ca350c77f0da2084423d82890d420ad48a546a188f6009c00a803f067e51b444d897127561e74a0e90f4857711ec15d87f723250aee35084c30d761acc26487f720b21fac3f987fd236a46cc39d917905120aec158915722d25adc01f885d246e51b2350c4790fee461234bc2b90d221fdc34ac47b08f21a548bd84cb22fd1a5626284d123111a4623d8479230a13148c9448989aa422a10ec21109121fc410e448988fa11e423f86530b7614ec0b1874f0912) (q (ReplayFast.packedGroup 6 0x41946c64b498fe20d9259ecf5f09963d9213cc2fd25160bec13c4b378b162cbe321951c965319844234b1b808e128258ac0011e952bce0008b1515e63e2258ac00105320a4c7c24b1191b62c0e1d2906695eb0c3418880b295e70a641478f9a95b736543ae8dfa959b3da43fb8f80957f0eb44cf4abb83be30c460281af186d284e0288a129537016caf64a65828e4dda51dc0010da61b3c7cb4a3580da0e32518c7fb1f01284e2db819c93b7010c03581ef0161274e03682ab274d100620084070f5a0e64976498b82b649541f88460930b15ac90e4957886e105c31f8861aa3e085a407c3b3139d202600a80e92a05201e00a80f127091f1688e904703ba43c20fdc20503f51ede10290ef21fa0cfc878478f80224d520a4c3b108bd00560a4801516911da61e094548e1f153ca15424384861b7c01f95188e17048caca46e7921e23ea0f9c6670b1618e4340892f132e245c40c88170b8e0fa40f940398d0e5cc44974015802a2bcc01c86d788721984360c63d0f891ace31f95b325a60ab233ed4191261178620983b308b513e61e1929a88fb241cad944798fae26321cfc41926710aee33c82b8855b105c2f0421da09a45bc0f190f6828b15148cd403985762d5200ac30f00290076220801c804f0ef495c40238cc21c2a00ac039002a28ea00ec3bd28d1005627c952b004608745a482bb028a262c2c2867d003a0e7c27c952b002a0ab4013842b0cae11840ce83d106261acc136844308da11f423c86c10ece14ec0648145131608745a480230abe19e436b81d527f211fc4ed46d7ac4a4f7c3f08cec8cfb17cc33e44f9843a008c18b8582855b13e42fe82ac8d7710fc9eb44f9aa56008c10e96b289e71f34146829b23b1123e4049156891b181c2c2447ba15a452c16b918a873f181c18b8023043a1612156c023043a15f2011ca9b055a11ec1cf82ad002a008c081847d08f2274cb1a439f81920ab410e8b492a5628ec31f865f2ede2204498848d02820e7a246c21d0d062d221cfc39f091e15142a390d088ff043cabd447b88f2274c29b446f90922032156c21d16920ab424686e72bb6465a156c6b308f6005423c82ad09e613ec237914d056a09b2237c47908f613cc36086b30ed20ab4373846f241247fc90787fb0fe247ac23f921088df1b04359876908dd13ce3fb86c10d661da4156846f8dce484a156c21d09f22d2213cc2791ebd05160a286c10d661d9c7b7414588de0ab40a284f3021e157c30f821d169211f423c874f0a760324abd89da89e71b04359876d000211ec23c86e71fca3e447ea900f0fee1fec3f88fff1f8a403423fc33f289911be36086b308f611bc3b686e71fca0e7c80585511e0d11be23e847b055a187c10e847908fe274c29d8fe5029611ec0008f8d08f23f3c36f839f1fce200423785851fda130c2798fe30fce1be44038fea88ff189c23e839f055a000430f8801043a1b04359846f08f211fc35d8ef51e123bf438186df0ece14ec7838f0f02961fdc2c28f050fce130c4038f0c8d7711f4156861f08f2274c29d814b00020e7c2a88f95055a0fe4203821d004e00542c2901509e613d43fd87f120063b047e383650c0e17f414d819d242d0ab636086b30c3e11e423e82ad0ece14ca156c21d16921b04359876d0c3e1c3c3738ff4843b20c415686510c9e193400a80230c0a203c10e86bb063e04144c246bb8c021aec359873b055a1a4c32783170f1d1a5626584d720fd123e1cf847b230e43242a4918c855b0ab434686050c021b5c581847b08f221842479252855b181430085f90bde1aec3598027003a1a6c33a81d116061a5439d87fd0fd61edc156839d1461203e01380150c0a17e40cc46f18bf20672347c6430b1605c4a8e4603889608ea2fbd2952c8917b60919676891b158c2b38af487734004bb242b982460ae21cfd6c5091a0ee42af96c50de2203c51d96c50d1e2c6c1cf8b030bf2181450986f108f22cbcb61816f12ad0e7e53286f1004e007430185f70bda5b0c5098b2f03a22cf40b7839e8d1f5b143398801004e0074347498596362cbc50989db01b205bc850468f8416114c11d868f13092706415869a901f193c3db43b9946a0ee4b62801508fa11e4011880f0de22704081810b0af2501a53bcf9922ad28d61dc89d38d821acc3b349c18d821acc3b388010ce6270432786930dce465a4e0c6c10d661d9c23e847924a614ec3738f6c930b18143d1495b822a26121dcd6c507721bc4246480f891a5b121dcd6c5091a5b14188801d0046276c407895b02520ee2407c6c10d66005423c80230c9e1a4c082880f16350ee64ad83b91dde2992407c76522fa5d2c8cb478f803a005430286010162276c5818a770ade2c6a13ac2752955123e23d847913a512365a482bb804e0074246848f0cf6114c15d882d14690aee247867b091a200423d847f14262bcc3c787cf0be6178c58181cb15b6486415d88d91316244cbba8b1a8f1f2bcc247895b0c6e19ec1058801167a19743c7868508320aec498898b0caa48c4597880d2a261b9c9268aba8f1f123c229867b091a009c00e878e8f8b106496a448f803a1234013848f039e2ca4566448f93821f14246844d091e558c40749cfaeca48bcad8498d87965572247c9c10f8a1234247880f8576197c55f847d08f203e432b85350abe273a247c47f08f6) (ReplayFast.packedGroup 6 0x21ac1898d57010a04ea748c4450856581c91993f91c6e18640d1881710fa1184621893302c621ec7484ad5888a10ac56b865504464c5c7498461188619d40b181911c6e21f4499887b10be4fe40d18ad5178a3a460f380850626355a56acad70856111474986751c6e21f449892312a562a0471395271b4521f6222842b15ae2b547168e930cb618f4748887d0d013a4e91996b10d913a4656a8e2d08561954230819124e62b5c07687e51c663a3e31e905e95ab205c2158ad70b422b5471389290ede1f947198ad98cba31c256ac65f0c72545240bc42b0446580c7168e33102e24fe32e893118e121f62b18e26902f48c421582231c5a111456b95131bc24914a1d953f0c32389c919823b2a4e03046d196af15e515161ec8c4286db55ccb768526840f20ac71b85451c6619743428e370a8a24c491882071c5a2204afb8cb903b6544c6f0882d1c2e0db4ab98e330b161974b4b87930f225d2436a892f122e204456c8ad715aa2a1c3fd86090986007c42f8fc1034607549278c1100aa01dc9a084af0f7e25e44c0893f114e1d0413d8fa52855007e00f8019172d0db67168e330b1638dc32e8a2d178a389c2b8858309fe3d84a154207840e20b470b4207926248c444085451c6e28b45e2867b0416114440081db2d2e1e441b68cb92b42565c11e823b1bc2368c925832f040d0db60ed8ad70bd25d441d183b70766355c6f08193263e0cbc198836d11ba100c42f895d1f8221f40ea45458c7a38da29fc53f0a8a22ac4cd881696972d2c00893529d1b5e8c69b96069d131064a82845c9d0f105c06b951f2edd390e3308e1b8c72212642495129beb18dc32886571c6e389c2b1865f08323a9a6f2d5631c65363633497650356162c447884b1aef12ac2e44d718ce620bc22388249adf1984a8a489b882e226c1564d6982c622043e44d658cea08f2427c0872d92213c09e4d63a45a1a2a6a8c4911c3d353e21c84130c965c726a2c67526c6005411d4abb88724e1a48ac64502ee24520d0c1ab0341029e19e8aba813b029c04e80289a831bf436884c70e4934de06080490029334e9198cc987e2089209fc069027e4e6a142c6b707860cb435c86ad0509330ea2393e90a6d32961b494470425321e3e895de990b00ec39493bb129605c4a1e4c8380ea4a6263dd19b21a604c482b4c718c721a12005c7c900164baa61bc80108a64952608c58b0cba172249bc64f0af21a6a3cbc9370b8a4e0a36dc6db08e23ae412c87970ea9005600a923480cb00540324c05802a5e023f2c0150fc92e6e00a96e6972f0054b21495f802a257a2e9c0150ba52dfe00a91ba96ab0054b0c4b3d802a5c2a579c01527b92b3600a970c92bb0054638479f802a1e7a432c0152cc1218e00a94e490bf0054669434b802a0d2a3ecc0152cd51cf600a9424881300542044717802a1cf2386c0150fb11b2600a95fe8d4f00547f04285802a0a12319c0152c19149e00a959e8a4b00549444519802a4f5225dc015262112de00a86c88053005401442978dfe016c3698297006212dc9dc84bb01220ea4a2b94aa89771b4c99244b78dfe1b4c14b92fc86930bac25d42f980b6529c54d4007a556141429085250a4e1424a2382d128f6390c2da85b7000e4dac2cc92b100aa01b4037806922ba461c856918b231e43d489090c9048a1b5401a8153017604bc071885f10ca20d44ae86a70ebd001e00392ab0a421c34a4382f9230e412c8c484d71ad50be600a947b0b6a4aac28185050a42149c312862b1c861bcc125934b2f8a14642cc86c9256212dc03a8239029e40845ac8b9516fe2e6c0d59123206e135c8924007a556141429085250a4e1424a3d85a1288e0b4472183390b6a16dc003936b0b324ac402a806d00de01a48ae9187215a462c8c790f52242432412286d5006a054c05d812f01c6217c431883512e21aa43ce4007802a51ec2db85b52556140c28285210a4a149c319862b0a121684a2382d11c860ce4379800104961c3417c934b29365f1428c85990d924ac437b871700ea40841a4904f203a4144812905520ae411482986cd006a1dfc003434986920a548d090cd0a9246521a4d16522be152486242f98002412c8c4829d052a45b48ae82f906911c3600a947b0b6a4aac28185210a4a149c31585090b42511c1688e4306721bcc1258acd0fd6461c856918b2096463c8c88519005a04cc36a877f0d921bdc3868713231a4574003c73f048a001c3ce4acd802a4aac2818e430de6092c38886c90b3612e251dc06f27a128c60ab81f10bb65be403c9327089651fc200872387864ae2151c2a3293509c615a8270880f1becbe644018b6e07c495b4279aa1614e4250406180c210045188acd04f23e0420386992f39101e7a787f11ea63ddc59e8f6500ea135c751814328b64e6c79893511e2d01865188acd04f23e043f88a3b0fce2bcc7a78f531de23df437f806126ca0252200c279159a28c47c0840100023d3c7a58f531de21b4c030898316a910065188acd04f22bcc3918001080e0b047c08f4f1ea610045aac7e71ef911be31e866108dd101e034807d021e28c4566827915e600041fc861f1002101c0a1939b06c62d547a78f4b1ea6118478b86ff25c60cf49538df5194a37944a5864b275259d25aac001080e0fe41b1861f1e963d4c2308f17067a35046528bb30632)))) (q (q (ReplayFast.packedGroup 6 0x4ac1e3832081ab2a6406d80d509ee04ac24586c30d6a092c3b3832107964d12245c313143610ac53640d595320e8c27b824d04a20dbc462844907320e5c751824b01aa032409580130036122c05893b108f61d6416b9043141e021c57f475987460934125915122c6414442e88a1254e51b48d387f32c62467c2678a728917093c53c825104961d64245840e8eb33d2416b8f6c8917130c06b80db019209341258a27146e2a9424884c108f62b9416b9145229250c43ac88df09152b96126824b22a2458c8c0943111be51ba552c013004a195c4c34a27944e27ec217842b154a0ecc5724ea38d861ad43b34a798d861ad41258f4b0ece0b5c7b74a6d8192286c86b8a78918b035c51b84f714da0324ab0953f07460934128930d03b6035406d812b0036092c010836f118a3b1c7519043025a04a48614ec7954a1e6c5834ea3849a094432b93f3044a07bc1f8839694db0324a9f86b50d8e55843d586c30496454c16b8767234d13de27b8a6c928709544a14a6d953204ac5368ea305120934009801b04a2092c7634a6d953229b4751c28902563a8c1e283209d47036c144812b0026006c0578ec90882119c76580851d463a8492e4ecb81923b0c93a89fa9d9304ac14483209d8f5e5c98680ae89ef0a24095824d0026006c128824b07465a34057930d051204ac009801b04960934b4680b30192008476382890256004c00d824b049a5a34059802105160a648b084f722be04bc09490c49d8f4514149914f09ee453409493ce9d8b11241854a6d85120324095824d0026006c125802119fa5e5c05984f70252431a50dca6d01ae286a761c9e101ae27a2760c3252e6d3af642f940c9d77159c5ec4eb984fa4ae275bc0db01b2327a75ad7b717553ace2b58b689d5f19fca4a8c5e9d5b3ab481f913103c643aa756cead205a07848834ead83be07748394ea9827655e43434e9f8ac62e223cbc3790f2d3a569c687c89aaf40041184a7f854e29fa6a8c32d07820d9a40bc64901b25db23bdc64311551c5633a89368a8b113c9b1447f8cca15a4255855a840f151470b87151c6e1dec5e2820715c6344a103c47f1276236c2a28e17040e5b2471c447f8e2a38dc3bd8bc506db18f44c2420788fe24c491882072a7e3784ab08816840f24ec46d8931246223e449789170cf6113c2a28e170e2a38dc3bd8bc50cbe11fc56b8c430c7a5a5c3c8845f07460ecc1db8de11aae35f4716830d1b464e7c7139573003e217c11f81a306da38cc103966f249d1dee23f877b188654fc6f095611c5a544c4c989130e2a38dc32f8c708ef711fc2a28e171d2a38b46be8de10ef610c46d18e9f1a2635442f08ea7887228b471c4d518e2a38dc31e85451c2e11fc46988d92462244cba495270d121d3c713855f0ace354429b4e9f88fe3a547168d7d1bc2151470b8413101e17a4719477b88fe3a543bd8e2c9d2b1c5471b865f18e224c491895131bc210bc74f8d13089e3a5486d8e269d3f151470b87151c6e18e41cf4e9d8356473256ac44f024608da23fcad51a261c5471b85451c2e197c74e8da3082a11fc07c8a2d1c4e38e431d85632ea511fe2a28e171d3a368c38a8e3715aa344c0648bc50ad611fc71c84392efe5c0a23fc56b08fe503274ec0c90e2a38dc2a28e1701ee48945e28e270b0615ac31d8985061a0b9c49a893b1aae453443588db2e9e117a74cc63b086e37d63ae8e8895ab151470b8e990cae389c56a8bc501ee368c3ae8df49d333a6474e8bc501f2389c6d18e9f126248c4a934e9f8e2a38dc31d86632a293a766d185451c2e3a6e20a962a9d33531c9128bc51c4e2b5638a8e370c76151486c8e16909f113c6a24817aa2638b238ac5f91c5a181462187151bc205c440b47158a8a385c300860518861c545e28e1f15aa20ac71c842f297a03242b4884e95ab151470b871515aa18146218bc50c02387c04385f91c5a17bc719865120b246cc5a5879b225637840d5842f29d2344ca5e8675027e08e256ac5f91c5a190c3028c43178a180470f80870bde38cc3c887f10fea41648bc96971696263c895890f03be49424e0c67313811c5638a88e721b6058c2178de1102f17bc2fc8e33166e38b238ace270c02387c38a85f91c591c56a7d8da32a4e263c487875d0c8e18146218651090617bc719942f0b1637842d4816329d1151674c85450e2a20b471c4715902e1c5471b481795aa581471688171a2618e46f2d4eb1adf222c4c24ad5902e344c56a86510cae195471b8e271c5a198c63889312462549c1878da295ab151438a8e3715aa2f14a9594c71c4e368c31d882d1c72549c4c989131add2b5638a8e370ad6310c38a8e3724e60324344893510d60c4c3ad8d568e2b20c42a2cad50a8a205c2158de51c6e1944a5f8461062e2f146898ad7022a435498980731a6e01a403a9169225641648c981ab010e021438a4de59bca158c2b58e272a562f126f2c689125e48b46f28e99862e2f126f2c8171a26110c08a94eb2b5a379471c4e97aaf204ea56ac42b10fb110c2364817902e2f14a958e2715ae3a3471b8ad51c5a1114215887d126248c474acad72a26549c6f08da3298e03dcb578619043e48cc11d811b00293a362158651297a3a342304e91905a139240bc42b15ae3a4440b8e370ca25e8ca5e8d3708c1205e748810f102e15ac43e8c43126a) (q (ReplayFast.packedGroup 6 0x94401083b90fbe0f0c06a83f1085a0e5c0e887db153a042c06b80e113ba278458e47db88aa073c51b824b0fb5042e42e80d5085a004c01089e1021642aa3edc439082e192c4f443b988aa073c4f38a37077210b422a81cf0fb628544cf8b3e8fb710e43ed499f95ba06b474a82510496058c0b7836b0f4e2cc21dcc455039e279c51b8417133e26f4a698a1d139628541dc8a669397116c468899729b627c44e78a42937b272c21c84170c96116c468899729b62a2c74389bc93972b7454e89dd058710d4161961a8fb7105c128824b0c96269c3ed889a933f11540e789e7146e105c5648b3f140a2a4c32584352c02267c7438b0d14aa27844e549e9934e53cc44d49e7849a0f0c3db839c91db0eb447649e18026009412587150ff617e43f89718938f1b7422e49b98c7a1b721f2c5dd07ca49aa4d8c32524d526b631e9696934f5b9422d4943882e4ef4b67491583461722476c1a90cda355a3b6ca372b42283a378c7ed26f91b7646c848b9226261218ec48b063a2802245c48b11da2aa2299c1a922550fe6268945e867b162c48a431d93da05dc4f04205839e18140098025040a194437893fa840b073c1fc8601063e0c7430286b50d8e092c2fc87ab040a27b44f48a011286279a102c0250026065c35a86c70f56081419e86b50026006c261808b016a129429942058d6a1b1c3d58a7d14de08144a643f9863a073c30286b50026006c01286c707f210ac0cb85f90c021eac058833d094a14cc36e808713591b760098021020600940cb89ed134e278476196b914010fe63028013004a17e41fc819d29fd0c760e7860500260094214831d0ca21bc4230431d839e10a418e83f889ef1b0c35a824f049634443b282f087f300943028013032e073c41894f10d6a006c36385f90bde18043d5833d03aa129405897a30a660fe40438a0e87f3073c41886051372269c55289b0863b0c740e7caef0c0a1b0c35a8013004a1b1c12581cf0ca22adc2fc87ab033a118421883f911ce1db427b86dd138e1d744f48171151d271e4fd8171160d1b768a88343234d13de87d90fd0f363b1c3ae8a8e87f3004c01286050bf2067435a86c70f562adc0e78129134e271c1fc817104521b720e7c6050d6a004c01286c7032e17e43d584f7156e073c0b888ed82da28aa0e7c01b004a43f43cd8a791056321c51081cf158a23b452849ad937226b44e3816d12991ede126801b004a09440e896fd03a90fe63288013004a18142fc819d08c210c42f78a99156e275c328846107f21b1c012859f04121b0c01088e70f6e19d4a6547b794a2293452a875d285d14ce1259049204a4cf482a85a515510cf60098025033a1ad436387ab13ee2a8457b8171129904a6094812b0c0a0934009801b004a092c3fd85f90c021fdc0ce80b11d9a0b045388a6f14e6279c1d9833c825317e409581290f6e194401086250c0a1b0c35a8013004a06744c3846108621d9c083868d0a66180425247b78ca217bc10486050026009436385f90d3606744c3859f08c20fe421892cd0c6904a609485f90c0a28840128013032e13dc3db848b220104a63028a0f025228dc55b8a1b15dd1ede5748a79155104a6302812b0026006c01086730f6e1a6c300864f01620414094902089ef181427b8a008f6f181476b8c870ce617e435a86c70f561edc095801300363b742ba80b11daa1fb43f596309dbb04ac76dc6010b011ede0128013032e092c4f38a6f07ba1eda76bc6bd0d6a0a2476b86010e75288600d80250cea288276bc12b0c0a004c00d8289015e09341258ecc9dab11444124ecdaf5a5c148b0828d229d3b2e44092311c964ba48a34ec9883211644699231156e28dc43694fb16565644751ca992a4e2c5a572d2311102107c72592e923852a964e589ad0c965e1421f843b13ba321c4de4a799456353c5984a6d90562692513c7b91d81287621b843914cd286e6a78b5091bf0c948344759849a094422581cb0fae0e8236ec79b0dba1d6453388c5887217723acc24d2206076c00d80251056321c0e78a4321da06b41be8a550f9e445a36ec4370bbb544c92385e089ef27b4b9289e0891705bc0b88a1c867b021c99e87f5208d09d604381ec837f06fc9cb421b883a5c7206ac013004a0944125836506c61e9c0cc40ad82560934009801b04a2092c010836f01aa122c14484f704361e443ac8449072e02b45cb8369020607bc85390a901621b7426182bf21621bfc13a40ad956e1d6410d84f709160354095824b0672237c0568a1b118a0934009802504a2179c0ce833d07e20e642ee8396918b13dc3ac848b11be02b4126801b004a094446281d108960e643f380d50436009400d87590916237c05688c503a2112c0d1807d049a093c272877d0bfa0c2c087813510d221ec513879b1401289e0f3834103d5286e853833f2155237e3ac812b00264d4c462c4f7049a0944994485d820642aa3acc4f70916092c12682c104a211243f583988437112410d433d802600840819437020d086e10d824d09ee09443f183988437008400984f7003604ac06a90b502062e5c8ba824b22a63ddc7ba824f04a21124207821b21fa0cf455b44f78796122e542848b01aa04ac126801304a2092c01084f70206041c10486570642110421593fb072e4974254968d1ea513de126824b214e42a414590aa8917) (ReplayFast.packedGroup 6 0x130c2778a7920ad038e0019177027e468c15180e3148604b2151c13f23461b4c36791551e2246c2096c03b2322000c8bb813f234643fc071915525c6227442c812d23624bdc82b84cf113d04b60019177027e468c87f80e322aa4b8c953894b00764644003928f2752415c265804726a605348cd40e3807646440019177027e468c87f928f20ae0ad49b5403b800645dc09f91a321fe3dec26e803b22aa0a8ca3d91670b6a46c49a88053af8a44a201dc007000645dc09f91a321fe1b4c97182992881001e09f8a8b2345000e09f91a315163dec0019167000e455402982a3054a464403990d3006b0bf424240078006459c154803520ae04fc8d1829b000d00d602384ef1469001e00387f52361001e0019167055204fc8d190ff1f06225c43a8007006a415c0238a92806b130c15484cf232249f49cc925f2b6e44a2003d0ff1f064a9c4a5813f2866468a001c13f234643fc122800722aa0a3c01a800320ae016c3fa91b12b5e3e0a001d0ff0076011c27792f7057a4f340fe936b016a299453a91b121a644a402a90b71f0602ec0014035800e455409f91a3006a415c02382bd152500d6261813f23460a3c02d84cf09ae46448cd8035009a42dcad790ff1f06095c26f40359ef63df426d91a9006a0b4416b90b712ce14b40a586ad29221f5496685b10bae12fa01ac13f23460a3c87f803b2b5e24aa003c13f234643fc7bd8f7d00a61bcc159944504da42dc168803505f2130ca3d92ab0b6214245499057052a133c8c880070bae320c86997c5025a02ec894808d10ae038a549c4c303fa02d42958a8f80de466c265919085f3014c159813f23462a3c14a905709de4f340fe80b50a56434c03782f8951f014c159947d236204fc8d18a8f20ae13bc6b54a8f8d9e016c97f4a8b8dfe1be48b38a7d85fa46b253cc29d280a227a539c005233529c614c92ae94df4a2c8b344dfa3623be48d444858aa246b217cd1910a8e466a09fc7f7236904ce2ed912880d304cc85b804d02820be482b8069090a130c05982bd25ee4d4c09f8a7122ed12160348141009a0a3c37f86d30e52252c4a492a7127a50c48c884df016602c415e917725c6517453742f98da6135c242413394e6415c26b813305f129ce034814309de011c05982bd22ee4bdc9a9939b14e346c4894935121fd29be87f81ef2251299e14e905694ab0bf4528d1ad09ce13d40a29190949b15248694a4385324552515cd3721fd28860069298818b0314291874a943b08e411b8619199114a625184a50a5214842d686349437004400681d4942b5e94ad04a058ca62b4cb9949e980c627a2375c3c30dd5280633d8c36901f104c40742a380020a8a421c427108527fe105969084df00f413749fb853a3efa244c4d1091123961d4978290e31be443844a9808612a200fc011003d009e2208026855f0f0c47241f7855e07da36fc6df2f29096e1a1825a88130ff420449f7840e32e24f8c82b190d138e27193c8903f5ac440f49ed80b6529a431d43b10c5173e33285ce93d30a4c76946eb88922b320bcc6eb02f1279e2178b9a93c31014b24474788261d1a4eec6652ca90b7e21182de9397036cabb471787861c5a152c001054926f633d939c93475884b4e499f800246fa205c43b2c7d1026205840890bb062c92447f9886e5c0a3edc447105a558a1c5c38b061509464ff8684837f094412681be8edb093c1288801088e103a3b2c06328ce46b49b391a08eb3496c8b34743910224c44c24735886a197c96b412f882e10dc3318ab308ba04bca4446ab946e565c54c464988725d6a2c4c59f29950f6e2d685d4877309341278ec487031194228883286ff15c458b431d882e192410a42c58d861ad491287648483093412581cf9d9a1fe4401419f849a093c1288f4d22d23d3ca5040bd8f321e543554025946e18fc55b95a3004a17a405e824d04a2067c3e8844d037f1cd41e68398833f00940cf85ff1429067e55b8a37017a287406a8455049606fc469819f079a20cc57241bfadd61c143d68417049a116c1d18e4b073a22340d1868b14c102f655b8a370482112c3ac80bd033e06fc3d681cf142a10e4b758704839f353cad097a5167d06fe126825107320e841d181a3055a28540b68e94833f234c46c8881122656849f38a04817b09042258ab7049a09443e883990746117c46988810ed9009635a86c70f5628dc0e78ab7004a004c0cf9725037e092c05e933e8483093412883cd261906fe31f831d1402486c10d8881086e10d44988a51158a4f9c3ac8b20817b5c9412680bd0482392c1d28931158a06fc9f38b2084835c9420b824d04a20904ad8906714a24c345624241882e092c76588d2817b5c944d1863f082e0804126824104960e8c3fc83db079a29f4562843520ce0c940f289a72eda234446988d711921b543ca8881246222a416a80bd0e86486c974803502ce0b141c0837f053e46e402c86fb2a310b1613982c4839f035451b8aaf2e4a2c920ccc79b067903562f780d48217105c91688d108b903560858455039e20ac33986050332162406a41998026009412586050bf206641dc40d581aa004c0128251049617e43fa95fa87731fb43f18368872f0efc75c410b96a211540e7810b074628dc125864b2cea5b243c888d31ad20da2085c60508aa073c51b86bd049a004c00d80250d8e))) (q (ReplayFast.packedGroup 6 0x2402e84fb2336460c82b8033000a468c04c90d300ea001c02d91670e3e012a003c13f0012000c01a805d09f6415c00391772306468c4fd91290bb600cc002919b0132434c04882b703b6078c85b87b71455001e09f8009000600d402e84fb2336460c82b8033000a468c00381ef007e252c4a8927f10b23aac7948e1d011e14248d490b7055231ea02ec0032306001409f91a30da2038c8c886fd24e200d482b80e3232201740028003230600cc073808f027e468c00487af1d55039e09f91a301c6464437e800323060014a4740e389c2002203dc5150475012e02c8133250d00fe002813f0d3a468a01ac0050006460c09f91a30da200d48d4804b23361444003872907f24d644a4802b007a00fc85b893d21fe45540a382e7056a510c2548359225245dc47581f9287e459a01ac009006a01ec8d6800909ce46442a3830121a501ee0019183070e4554002813f23461be4025919b26b242dca1a8a4c809713d40044005800a46a4025807b20ad012e0259167051204fc8d18f7b1efa0a7414d917704ae455203dc0052352002403d8a50809704fc02591a280f704fc8d182fd22ce012e14a828f20ae0e1c8aa403589ea466a002c009027e468c01a9167052a0a3c149905722aa45dc02281fd09ce13d44a28004806b00240019183027e468c368807b006a001c8aa829b20ae01b40fe894709ea42dc11a919a806b002403d8003230604fc8d186d11ef600d417e91ad0df20a9402580e7216d01ee09f91a322ee2954533403580e601ec8698035232100260019183027e468c3688f7b1efa051482b803301c60a2414e8295053645dc8b39155000e07d48cd825723521c944a5927f1d56002428490b700960b9c0a587d50549095e37682e904d60d54a3241f584ae464409f91a3000e000c8c180330da208d46a090b7129607d493f941f2351095e09f91a3053a45dc003829b22aa0a548b382890006460c3688f7b1efa0a1c1768235216d038e12b80e32322099c0019183028a415c019813f2346252c4a8927f10b23aac2848297216e0a8c8cd941f013246a486994af235a1be4154c003230604fc8d186d103de172c1a48eed22aa012464290fe85470a5c85b813f2346000c8c1814520ae00cc4a5927f1d5614240a58580852f04fc8d180032306051482b8033129649fc755850912a2216407191911c3a4edc8cd90d3097a1c7c8b3805b2f42023a071c0032306051482b8033027e468c02e95bf1296254493f88591d56023c284812b0b66038a133d177028a415c0019183027e468c12b895110b227ec8948f7904ce5f148c842578006460c09f91a30da24cb4395919103ef04fc8d186ff14dd07d609f91a305120a6c177915483df016c02c916724fa44a20a2c13f234605148b381ef232207d48aa82ab0dfa01b49d390ff03ee29c48bb41f7828a459c15581ef232207f49e6852b14e507d6bdc804512ca07d20f7ca6f028b04fc8d1814522aa01140f78289052645dc0fb919100de0e320fbc13f234607bc149917726ee4f340fac14d14e507be0a2915503de0e1c8d441ef828a455409f91a30dfe000c8c186d10e52252c93f8009216e07bc8c882b5028e4c8a0f7c003230604fc8d186ff0da2446c3944145827e468c14781ef129605120f7c003230600fc09f91a3051e49fc9538eab1256142416881ef0ed646a20f7c13f23460a3c00191830da200fc9538259125649fc7c78eab0dfe091403e8471283e1d5428b86db233616341938785029a21bc09e8bd8828b000c758918281c716048cd406983ea2d2a01bc56b17cd00168cd80052321000e00180e3006e01a4277905680d3000c03480e389da468a034c06901c6459a034c9ed006e130c03e814522aa2a6c275919b00d231ea0a2c14500061bcc1598744828b0a5401b84c3000645dc14b9155049607bc0a290b705ce1b64acd91b10d9e27a48948d3703ee14b40a584a72c4204220fbd0d32336151c26e919083df1bfc01b84c30006214c42c893d12a223ac9d491292362055c7c9959b244a16e20a2c05b09860adc275919a81c729f40719191006e13ac0a240e389ba00de001805127da46c436780e303ee00dc0f7905704ae4554018946d254e252c151950b235221c48d682a9265a464403d92b48553133c26b91910e4e466a151c5b70005095ebeb800283df00dc4e98002806f000c9f691b103ee1b3c8b385b728f6455401b89e9052e44a482b81ef054500de00185b728f645548b381f701c64fb48d8803720ae133c018919128da28c444b9129127a23aa01bd167000616dca3d915500a2542c8d481f701c607e4151912911d622849538257006e42dc0a380b68547014425286b502ae01ac1518028806f000c0fc85b728f64554028950b235220ec0fb80e327da46c412b8037216e02c42968a8e806f0ad40a39155216e00dca3642a380a220ec3b792e083ef45dc096c7fb2369038e001828901c645dc01d915505360a3c82b81f722cd00ee3798744800704fc8d1800322ee04b401d80e385120a7414c829320ae45548b380470de609b40368af4807700ec8c8812d01c644a4151800322ee04fc8d190ff055246c4947935120ae459c02382fd1f7a46b40a68144855304b401d9191000645dc09f91a321fe4bdc2da905728f6133c44f889922a904b601d9191000645dc09f91a321fe) (q (ReplayFast.packedGroup 6 0x236c156428f8862488c075846101f60a3a279c47108ee544c278c79b25f5136e44694ea8467045411944b789b612dc5a944e385de524a26dc4db0c0a137e2fc846689b720ac3288673100217bc2848b3b2a661814508837314c62a0c22984bfa6ea207c68d874a897b11c4239808709b1119e2338a38896f18142fc84390a121804238847708ea17bc5088b3b165a119c33386410bba28e455c865129d2268c0b18f5528b216a2233ca1108ce2cb2254c47108e604f426c88f310d10dce334837303365d92242ca21094111ee0d6874688cf11c423b864502de1a94b674465865a591a231c32d0782550a219c2ef123217221fcd5270eba264447e851e877324342d4439394d209c451e43918cea194434d423388e611d4336929704650e06334820308ee11d43bd8380871b080c23b84750c2e22541184387883256c21c0c91906e50dfea71890886e711dc23981ab0b9107b604283b503d90dc6213930886b3073c11f43558d1255e43ad4349a3e6427414891d8864f203432386431cd9008e323802285f3539c9c78ec085df11d423b88aa85db544c59789930c22244c63842e984d6505c063409585160252169c6cf251d0b1633a823504750ade1f382d510c10ace104898b0c690aae40a95f68553105432442a7828e0b3406342a588620892151c3252a4500fe1fd92608027004c01f4297802634da04ec01301390a3e009884e851b004c6a2428780263af2142c013050909d60098e9284e3004c746426b8026201a133c01310110056009801480cb004c032425780263012127c0130fc9024e0098092849b004c4f3424b80265c42120c01316a908d60098b3c840b004c57941fd80261baa0fcc01312b907de009879e83eb004c43241ef8026218a0e7c01310bd06fe0098716833f004c386414580261b2209fc0130d4d04b600986328253004c29340e780261492071c0130a31035600984b68053004c014406380c64de2056c21f04420fc404cc619047502462098648811f19444e0406fa0c201bc8eb828d213501be14d828f20d5017621790da8027004c18b805d0fee02445a2865f027e2a14096812915de01bc51b940d14c210dc0a1406f81222d1409f8a85025a04a457780130d861ad4126824b281a01bc047965914c21d9c54c814d028e29ec071979f0a8e02b423d409180ba20ac094405d825204fc5428aef00261b0c35e86b50d8e026439d805d0c42035433986510af61a6a02ecaef02521af409f86b5150a0264073873b0832004c32f863d00ba4b5c3a7855f0ac62c5c0a18a3701f2195cbcf853909e218940488ed481cf10cc21a80e715ad050e20c923f08b904a60a18833168a1df409f8a8515de004c0948a6114f604b48d7854921a9050e5778b5108721df409f8a850832004c0948a610286283c55f812d07722b5a0a1caef01aa084409f8a850026556455b83b11d9104fe18a8012825b004c126824b028604b2099c82b235504b60e7848e80df0b140374129849a093c091962281cf4b7c3e882ff037d01be127824b01ee01ba071c6c30d7a1ad43638a610c423a6458b40ad8d7a28ea04cc24d04960262048c24b049a1fac0484099a2ae46941479168812313cc3e691bd052a471a012c63d24f2544a010c56b2339006e21691b68027004c20c842315de0c3c54c401393ae00945a2809115de0354328809908c2058c0569225162e191c5778013003600840949559141e038c56b89f107862d445cb87912ce9038e21a83ad08ae235443d82750c022bfa056c9d7004a2d140488aef0132035410480130036008419080ad15ae04a4aac962107a6283c5958b97075a190c3c88f532cea49742288b50813303542178204812300945a28091084e0812048c025168a110c048954a804b275c36186b5049a0094577809901ce0824215922501c61d9c0568a9916a22b5c330819f025a49742328463088a45e4b5b8a6106ea4d32096c43d162a3a2c7c08f6f05a611ac7a9837706e22332073c02515de039c1878a3713ae004c01081031532035c7678ed124ba119485c40e7946e08040128aef13ae1b0c35a824d0026092c0108467084e10a455b8767020602b454c86ab15ae035c43f83252166429c85590a905a60dcc46440e3841210ac3b6409993ae0dfc31e8099041210ac3b68b510cc21a1c4989231061e3a8a04ccb17146e150c54c842909ed009631e89d7138e115433f86c30d7a1ad42198435087210dc56b8b5114c202b4400820b09ca1f6404c8024816b175431a409988620824419880107024972048c3d10409023e126824b0482123a037c43105e1017631e8e8880a748b44cb86592a1257e2025c26312bd00fe093812500522cf4b4d4035a7524ab4a36400987260e44207400784960b34014400582a6017c41a40038006460c09f91a3000a130c26384d109aa46448cd9057000e4a2c1388758800f04fc8d18003230600142639191098607dc3689365027e468c0019183000a135482b84d12336131c8c8800722aa0114271806f098600242ed91290eca459c38f97b9054e29fc05a87690622510a004c13f2346000c8c1800509aa415c263919109864faa003c12d22ee00142618003230604fc8d184d12336131c8c881f709aa415c037928b029a459c9cd90ff25c6225c49e945d00a5001609f91a3000a501409f8003006a) (ReplayFast.packedGroup 6 0xbbe119838105de13645198a5b0866129c28b89d0894f08cc2928b130c8614ac30c861f094e13cc55844a78b42129c2388477085e594c98c84bd121616a40b1836b043e0fec20180e52d622dfa25ec5bd097914ae321823308e211dc23a94c7152a1d74a178ab1085e53a41128163019216a4373851e8a4b08cc28b89d121b610bc3478ab08a2f190c2d085bd046611c423b845b019a15ec558890b02e216a2219c4330b7a1684119847108e645ec82484e70c1110ce17786430b4216f422d866708e211dc2bd84331216145a26cc2ef09b216842de845a8a2f07742d444d98c72199c23b8475285512f62bd845b846611c42398f5b08b63d5225bc44501324fea233c2330ac6296a19bc843066d0bbe1c08b5305de298a22dc4dd0c110e4e481855485df0bbc086877126fa1eb423b847308ea19942e3891d109a59b42ae42ef905a190c238847705de16a4486893115b20e32177c64309e608cc23b847308ea0bbc54f8ab108321974638942b125e24ec1f4891711b6119a177c38d0cba0bbc638438d84662d1a177c47708e611d4497893b122e22d446d85c907d20f8c0d181ad03be116c1578abc846708cc2f784b705de13641c68b41145e35c42238518871b136417784b7071a08cc292860108e611d425e8b05147a0e4c32894bf27f610ac06481630a2e2c7c86d89df022a518c7d38adf035644b450b451788e211dc23a8516897b0e3425e82328a331fb4a9644d989b20bbc2f78b410a561494322847108ee0ee428c452b846614942f7816f02ee281caa88aac8a33146426c85ef04660bbc5a092cf0ee20e34482847308ea155c336810f281a295a28cc4d90bde08cc1778b41259e1dc4100838d0a4a11dc23984750ef624142a944d985de136433485190a56151c0d58a168a8f08cc17784d90a3219a429581af15be11040d185250c8a080425b83c5225a0fcc2dc839a8a57149432282010865146633485250c8a08042e5823289b30bbc1c6823309b20e34119852508e611d4b03858d2f45136653484bda59e14ac6b842ef8466149423884770b5e199c25e82010c8a15ec48582ef0a32138c2d485a703461ee40b181770f225e8c522888714810bbe2d786670a4a12f4322820105de22342bd887f096e08cc300843f27ae13644fc8e57253e2b04a978aa289b312f421f85af0cce1494322820105de22349eb857b121623c4108838d046611c423b847309b2146427185a900fa068c0d787ad02c616d41ec81fe897b16bc33384b70b62175c25e85b3045218142a345b38c02288c119847514321844b038715123a043c4d7884d13b912f62eb864f0b6216bc33384b7071a08cc292860108e211dc13893fb2a56058c2ee8a49136616cc2d489e5097a24422eec2330bae193c9fd81630b6216bc292847108ee080c2bd890b0b51175e2d885af0cce12dc11985250bae28a432882710b66293c1c089fc8baf16c42d786670466149423884770bba080c2eb88f711f6245c48786110ca254849fd4611846611dc2398a19122a5e8a2ebc38d046611c423a85d68bbb16c42d7838d046611c423a857b11ee175e28d80c9297e28e22d8c6430a4916be2f78b3a871b149432182331062157c2f78601071a2bec2d78b050bae17bc3008afb0cce194451186050b6116be2f78601071a2bec2af82331ae24e843d686511446080433284e2871b157c11985af27422d4c2af85af0d3619d42eb838c8b6708cc292847108ee11cc9fd842b02c644b42d945d78d3619d432d82330a4a11c423b84730c0a16c42a393fb0856058ca7885b38b52242c48b857b0b8e080c3dc8a448a8f28644f182030a8d16c61198525040216c4271843308820f1ca7887ad034659e22d8c47108ee11d4100890909c6243c3dc85a902de27ca1c6c2330bde295c2b48561139a2c3ca958a2f071a16ca2d7c5b10b5d16d6119852513c627cc0bb801d13dd16be328864f0b5e08cc2da86650ac22c7c2e5cd710b731eb427145b58bde158458745b18ca2193c2d7866b046614942f7847108ee11d4484890f0b5216c40d197a30b6a28bc50c86050356278a2dac52508ee11c423a8909121e169c3c885a902c608cc0b781770b6a138c3dc860513de221c4f945b58bde16ce3028a068b6314942f78519145e18140b78a068b5f08042b08a288a571dc43d6852a8b1b068c0878fa68af711dc23a86671169151e0d584328a5711dc23984750cca154cac785c689c711dc23984e28a4f1a3432893fb297e082440092cf018a16ba292c5f916590e3621f866f040211dc23a88ab0c2e0e344cd8889034606a4a738acb155a00743d695f88a33199c21945178c82146c37385a88a2b55042a4834e89bf140c06a423384662bc225bc23310622bc2219c47708e610ca254d40d295e26f21b9c11b01ce239a119c60504660dcc26f419b8cd206bc72b819b0b910dce50885f9165a12a42f78b3b06e6298a254c5ef096e12a458786430a23436c279842f155912a633a8651096e180423884730b7a2c6407c88e721b61dbc66983f1051a047c028929922f5119e2e481df08b508ce30289d90c022c04508823314c617bc2fc8b3b08ce19d404385690cca12a428880c907e252f2119c601160210dc2b48232897b23d425e451188ee11cc23a84bd11e24a0c48b85552cae1722251c4b925321ab400684a289ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f4330847108ee11cc23a837307d250ac34283e3126248c440585252a563d547ad84dd13464aac7a39475049e3c4c1a18a408a4b18f4342893511ea11c42398525049e26cc6ef85f3149114960b1855708e211cc7aa8f5b0b6e13744e48ddf15f10fa61f4855d0b4218f459d866108e211dc239847528561a142ab893502c623d436b8a9f085e14944df8ddf0be62b82292c47108e6436c7aa8f5b043e1374a4843e98a4a0fa457545258bd22cea1f4c63d08ee11d4330942b07c61a144989231101624ec46d83e9270e1aa4351869f0a4a48649bf879c8b1b10fcabe455788e211dc2ab454788e211dc28fc6430b51093e33c847108e61a8422297b5018208ec127804d0bb645ea28dc2970475145e07281288a2310d412843938caa18f4540822101920fe2119ca3900e62d4c119839286e711dc23a82030cc650aa119c2330a2e2d1c31e838106e62cec3e78a632c821dc432f85630a8d0dce1c0863d0a22298c31e845306e64dd4ac681cb13fa2b0c32f83ad05dd0dce4ec937506e607240fa8ab90aba2cb2288cb0f14ae27341b985111645145e1c68b3b0f9e146cb2087710ad61a2449792830a2d146e1c08a628a2f11cc23a865f0aa513ce2ce81c303024fda233c91306d90e4e59d87db15e10e0633185ae86ff11cc23a80998cbe1552039ca3900e60e041bf84f30a2e02641c6865d0726270c2b1847108ea1a0496d893108ce26da1c9c65d09e611c423a839315ce15c434092db12622a34233c8f90862553c28d43938cba11dc23a84190b71026628b84f3046611c423a97b5019202644e88b130726159428d439384665814593847108ee23dc47d8997121e169c3c8879b125a2ac45a6888729b62b4204cc5172f6a0324b0284f308e211d432e809908ce270c2b1839288cf13cc28f856b0cba11dc23a858d08ce293a2c6d3fb0c3211cc23a84b7088a1634919451f8cba5ed4064847108ea147a04cc65d019211c423b847308ea272458485710a3623dc48b88b50b92080c0d180988a3f15c41c945178312062c11985170316061c279847108ee11cc23a865d28563d542d88f5a8a2f190459344678406296222dc431043d0dfe1c0807306fe4a34111956107e60fc407880e508b6119c279c2330c7a191c5894467819208cc238847708ea119c5898a5b152a080c334875d116a23dc28f44678cba119c31041bd836a06f4135445b82fe172c102823686ff01cc1c084f308b618dc305860f0c7a49141bf445b8c6605ec0c3816308e211dc23a845b0b52242c488891711fa16d406480f70c2e293c28b8a3e8b6b062411985b50c83157455845b5831205ec0c3816308e630440d185b50c23172c50e445b84662c9c52985cb0c2250345638b330f72116a319c23308ee11cc3198b2714a62c2432e8621043e02b421881a31522172493b95268c6708cc3198b1314b6185c119847108ee54fc10f8ab108621e6c54a85a725f254a230bc0f101ca185a319c65d08ee11cc310953f043e10c431989190b92068c056855d148118ce2388477121a48c42d3879b154e549c5444621819203c407280f707f2185e1028ad487f311c423a8a3f07f2293a279c38109e601ca2d8c4dd094113ce3348203046611c423b847509e64914a9f95a90c6e032445a88f708ce2a5428b8b1289e719a410185af06ff08cc593837f15610e0603982330cae13ccac880f9248a239cb44817b070216c452d8665164e2ac4101837e8b63058c2d885b4870308941f885cb046e334c0db83810409172e08f85ca8c23565426c85cb823600a22dac47714a62cbc52045af8c7a119a279c0730bfe13cc4e4943b0aba26ea279c5af0cba16d432b84f314a650ecb448aab083e172c57593fb24e617760bd85d781da08142bd45cb8c7a11dc23a85b9a8560fa496a44f38b5e197432b922528765a24279863d08e211cc2dc837f0f363d547ad8f730dde528a2dcc47108ee2a7c9fd81630b5215ac9df44f38c7a11dc23a84bd09e650ac49d8a8907d2236cb8145b58b6216ba2d9d5b9125d16c6101865d08ea11dc31e942a8b5f08cca1d8ab10aba17fc593457b889e073c11b455d8c8613ca1bfc47108ee11d4321879b06fd155e31c85a9121a4bca039c0731421151e23984750aa6240c341452b88565cd2271c4d90896195411b92330382189413582e9094d136608f958a88cf11dc23a82032855116e32e847708e636b4271884b07d2555a039c07314710bbe23b84750d0a119c49783e3116901ce2de838d0cba136417781ab035a01cc295847108ee11d431e84192856119c22d8f5503be16dc789452b8346291c55e844b046e18f4238847708e611d4a158f551eb61374641452588260ecc233c47708ea09441f4942a80e710ac0d581a300e6118432a8099896e294a039c1a3035619742388475013201cca95852514a6293c32a863b24e6032423383928a4b068c0d5809900e611149fc823b0c3205049394099885606440248a53044a111404c4073834606ac0d6865d00e64fe453143938d0a289428d407388e611d4087807300ca27242b583930d1101ce0d1801900ea01cc292819d10e62b1a292c47108e616dc8bd45178eba147a26cc38d08e611dc32e85c9109624cc25e437386e6503225ec63d0d09129e0739390886720cc11643818c4a0ba21b9c11f06e509d6215844504e9) (ReplayFast.packedGroup 6 0x4d404386c686d7034c1b5853287bb1b2467d436b97d639c44bd8dcc85df117cb6486a681a716bc299872701a60f741b58beb08321d64177845c86d7082c9128cdb0c96568c1b58439037e38221b5c64b2b46106422e90e111a61e4444087c902c6381c216924d065a0daa177c2ef11a10f762d787270a66034c1ee840d887210d471a43dd8b5e1c9c29980d3244a106422e88d324622204468899716723a0c7198cdb0cd6545c40d87750c96086cb67923d2bca1ec43b986d50f3a25c437c42efa45a1d6439440d381a62fac415860113e2074c8958d0b061a021cb4a40d3a44a114433988010c9e0b1c41589f12962209c3e381f90fd61d8c0698435196a192cad18ddd085a27fc132975d05e24f0c24c89e081a7114441594b10f8e19cc41381f90fd60bbc3d689f10c02489420c845d17d60c3418082fd016e08fc0d183dd1912192c06943dd88aa02141db87cd20fa09941ee40d391a6220446888bf1912359c6a996cb0f92021c1d683850196034c0b2840d21251c9e29987270b5e1d1c3aa8759887210dc69747559ce2106422e88d1132e191c74490e116723a0c69687510eae5504afc8abf0e021dfc3a5c7c3124e1be23a3c41913e216d469688ed1c6516d621b85b48e8b23449168729ac8a34b2393c5af051e14cc3938beb19b63a0c21c97271ce10a3e328828e8e4f2fac41589f11ce238cc1d68435102e336c76d83908e4b20ac272470d8ebe01ce4ac870c800b01cc00240bd80e602f2005c0730015090e03982428e3f01cc41e471b80e6211238bc07310691c3603989208dfb01cc49246f980e6248a379c073106d1bb603988408dd701cc41c46e780e64d22361c4310a2d14ce63585330d86394a36dd3cb03a11b26a758dce8d8716bc3648cdb0c022fac36186db1a5a3a0c730843f0cde0454043856927b11b6e5f58d2d0ce658ec7308e330cda045404385692da11b0e418864f0cea581c08785f9061e1a6c2af85751cf239846e695f7010e035c36146c999b616bc7388beb1fe2221443583131afe0c3c6e689cb0d8f180473046c390ce04da35ec16f11c116e690f92ea8a6716e472985af1a5a20c418985328c2b18541a746b5a92220ec99846a9885e145a2dcc5af04e2394a2d8c64b29cd16be73f8c6b17d615ac2dc841917d618f42d785b10d5225ec738865f06da4b5c498893b086a48c446d8207135a117c3c883b30d4a381a354c5b908322fac31e85af0b6237341b6893b11b61aa4355c6491d051aa690c8207058e082c00d8e070766117a353c3b31c1116e62dc8e5286d700041b546a5aae610bc19683c32a1e5c5c00f82410d47073cb7645af8b5e31aa30bc9311276392cb6045af8b722fac2d8820b0b5e200433d845326ea5ac466d86a30d3e185c483836c8d4756146e6469fac6e49340ea45af841620cc2d78f811ca61a7c351836d126224ec44088db2b424864719924d1c0d1a7e31e8cc119ba106434f46a3884a18f46d58dcf0d3f15ac324469d9436174a2dcce7f0b6216e419b8beb061e19062b5863d19b6373432f95808b7331ac2d88beb0b7210ac18982a10c7a3a0c3308d7f010a15ac320868724ea24d406496d88c832fac2c1904d010a35fa2dcc30f0b7118ce93a8929262e03b411a857a8c4315c473846179c0e568466d45b99b9a16be2d786611d0516c65f585b10b7231a47288d2b019a10dc702860fac5217822dccbeb0c7a34b486c85b88c170eb4a3045b98b62394a2dac4351a1d00e631e8038825f04bc4ab45b19cfe31ac1878beb1a5a16c418986631b9a35fc2b5863d0d0e24c449a923110d6549c3ad96f51ce114ce5f58d7f010a10ac82c94f12d5a01ac2998e328b630c3c3318beb1b9a16beac48cda8b4f111c41695368b430cb4a7c43e9877a0fa22aec32d2b850cde41683368aaf5bb40144527a9ba52fc3288209100219cc9678d7127420314293953b0c69151e3d68525803a5d8c013451b889e151411d81b3039d145e32894bd08c20124260c44b058a03049b144778f1a4b7223ac15d00ee07521bdc43f040648b44cb837b11910fa6213832d29f20fa2239c32d077e530a238c63b2a290fee337843f082611744688997103648b41a7854914f50fe61f8929a87d322344cd95f90cb21eb40d1801c871b20c4a7843738936084a177c71b05dd01ce039838d0c7e080423b847506e650aa1f1c6ef093d0e063eb801c86ff1e9c44343738cbe0e32177d287098201d47e04275859a08d2127c417035e19a46ab40a5888a19e428d86a081370294b32809b005108ce33c8129047d06ee3d6961e815b03b407e802880e701cc51c8233071a18f459d824f0bea02b41b989e4815b02b42fa89a90c7a198433c959913e606ec4fa84450d4209d4b58810f140615744f781f513fa15c4340892f25060dfa0ddc43d0cc211dc239847528564e1c1778f5b06f2176c79640ad870202b40dd89eb072710c4a7b41bb8702239c0568b2913f902b605681bb0c7a11d423b8661040622d4497868111ce158c58c41bb91ce18f40dd821f019203dc1fc41bb91ce10bc1c98a410aba294a056c1bb2b1a564c05683fb07e2047c2308e1504d50e06330816307d20f8c32a85eb030606441c089e50cf2172c11c851719a50fa631e8547121a24c434085f30bea159c4fc43e394060e040c3817b14a6172cac9424f9676)) (q (ReplayFast.packedGroup 6 0x220494f95a1179a17ac5b0476784de3aec010826f0ece5dec3318687126222043b6879788265ea23b6c76d16e11d9e010826f0ece5dec32f8687126222043b6d21b0bd217d40e14767aef62dc45b6865f0d0e24ec46d86ab16e509be2f4826e8eb318fc31c8cbe8d9f18e466a426f8ad609ba1a0c4c7232509be33f802105a216f42c2919d106620443e78003068214242fa87f70fe202e48ca919921ee1b3c37d877f0f7a25e493f92a704de096c8be947b22990d0633f80210b0a467441987cf0006204416885bd0bea1fdc3f887fb017246548cc916f21ee1bec3bf83410f7a25e4953896d04b64eac8a692ab22f9178e419919c8aff24c449d88db09ed118633f978b2da9116e22d8461098e231a230d18909aa412a22dd17b22fe133c82442a5874a237a0e4c76d01de00a20e1cb5d16f22d9c0b68bb481f7158c5f040218bea17a407d82a50042489433f85830cee20442de87cf000617cc75d9123233a1fc43fb87fb233246548b7877f0df61ef44bc898112fe249c93f88a711de253c475915f2516178c8c3846109661eac8be40fb83460a9433f81c3244a160c07d85f30bb63aec4ed857e81f719fc912858300421f3c00182a50862087c07d85f30bb63aeca489353233a43dc826918722fa1fc43fd84c923323cd48b741c380421f3c15288010862082433f89a508a6070c3b381c92c8217cc2ed8a870ff63aec2c28689126224ec91888db08b6276c3ac818f0976103c3c687c705fa542c82d82c10f162e523acc5db0396070c50987cd061a02dc3c5845f2f222ef222dc76708b515fe41d9187209a45f434484c9125e2f246b18b86854b17a401087cf102210c433f85bd0be60a942ed9225000615ac2bf919d230e1fc43fb8707233246543bf87bd12f225fc493927f11de253c259917d1076524410f44b3898e56fc76c84b32b9e0a2487b8055274e4132152c5f300421f3c408867f0b7a0a949459225000615ac2bf915f233a448c1be87f70ff61f048ca916f1302229c47542a58be600841528101292219fc2f9857f0ad61f3c3ac912322fa461c00187f10fee1fec3839199232a45bc3bf84c70f2d0a9633b87cf054a178a3ecc1cd038a00a2176c3090741008601087d90fca17a42fa82ec8fd310e4497967d12751f9636b86610fb217cc01092250c7a2f245e5856d0d0e24c491885e90f991f660108bf10dae1f62232c3c308c91f6633f8021244a17cc2f487ab17962f245e684830ada15fc41992028f9b2f34a898bb08eab10d43aa461b8cbe0942152c61b05490bb65b58be9177205c45f482ed17711f1e201961487430cb41d0476d8eda00a23dbc4390bc10f761ee83488f5f3a5c34447ab886255d40bc43678fe21fec1b3479f8fc21fa41b3478d800255b23c5d09509122c2c8fa476781d61d9a1acc44f06b11e160b882ec8efb1ab43d5476d89764f923b3c0fb02511d96a898e4c8eb7187406346ab88262c0a2cec0eb0d551186218861b0b3a0a9423080fb033916ce33185b30d0d1d66ba0919c8eab197c3a3c3ad04a10086912867f0b0600823a2c4190c911ca633f8571106658e2393c679089e48cc11d81c3039d1c963cd8d228dfb158c5f146ed875226c2364c019001a0672363c28324c51aae07d80288c431f1c0fc415f8f16057c2cf45f7878651522ebc93b08262c4227bc4191c9656c2111c9311276392c27b40239fe2241c011417f889e0b1c218861500f615ec0e782052d7648ca03dc1b302f601ea010c8330041034e20e821681971ac49f1407d80fa1814069407d80fa2fac72985f7019659c469540cb8bee394c0698beb0c423a0421c8b3508320334b648e0511a2234c3358997110248c440d95130eea1dcc73b817f19b208043258e8725d61f2491e80cb067602f441f88c882ff4a3411195611b960fcc4bd817f1cde5a242eb462197d6188466c80cd1c0a5c942ff8e768c430334702867b083248ec12b8e310c2a5a2421a83a51b9639bc22b9525273d17de2fb8e530c422faa353c57b0c4605ec9fa45f78bee394c5f5863d083215ac35545f781a6394c33d923b0bee10d47194641886e34b2310cae31a5917de2fb8bea8c2b10c444945f7883226e422e409d815a49d203ece7f01a62fac18785f700fa02746968dcd19b6035c2b585b9822a16e21a9c6ed0df9027618783d908865814496865724ea5524a1d83132ed64fec076933b1afe34b40bd86150ae6373473c8e071cc21e6c12a809d06a6454a30ac0391d0501f62fb8beb01a60c3c310807d1a5a37344ad8cda80fb2fac310830f07b25814215892d06265dac31e8beb0d0e24c449a923110d601f430a92db1ce118566e195131b2501f60c4953f294a03243ea974d065a04f403e96da8bef2fac069830f0ad617dc32085dd8cae49d4b4485dd27f517de3b58583232e39c43ae8dcc8b6b261444597088b5f32d465483a719110f7614e906c86d719cc4138771022a19b42fb42ef8aca045430a40d381a631aa09ac43708325cbc22e40d381a614cc5f585af026a0bbc1b58beb0eb21d14b81436b9b9e5b24468922d07b90bbe20c82ef11a248b44f885b50e510bbe22e89f10b6904d62d7836b01a614cc5f587251b9a04d417788d31102586c66d42efad923a0a09ac675041607bc11e8545021e049417788d710d604d406484a71c0e3a0c4628e78826b) (q (ReplayFast.packedGroup 6 0x184ca058c9d2432081a0d3c62f01f6069a23cc1cb08f1184e0108baa86070dc41818872834f18bc0d386130c5e1ddc0d380211b5e008405f867f08560c4c2c182a1209a021469c47778c5e00843bb87e50c27036c30947e58c5e00843bb87e5192a008c6d847e590ae00840118c9c8eef2eac96d86610f8e184a3a1d29d21751c7e5b794e717411c0eacc80be8c5f0aec05f455591021f9205fc555017e303a2aac0bf0aaa1b9c3174555817e3abc18885548a3b1474616462f80421556331863b0d0e24c491888088a3b569c5ff422f8aa2464a05fc743004219fc05f822f0ae2160c3b5919707cf1d7467f40bf817e18ec331822f0ae21a1c497928312d21dc408a862e845f1d0c07d822e834f008433f8583034d02fe3a180bf07ce15c45c643e7817e34cc3a180210c76198441e8686817f1d0c07d874307ce00845f8863b0cc602fc34343e78cc618ec343892f245a53ac117c67f0e86160c01081a78ed63ad48cb413784fa0b0205fc5710cc624d4435893111f224bc941922d0c762d3c6ea84ff2c8a0454b70855501b60f9c11781370e06147405f81a7034a02043bb89630e3d21c696d8dd490cf11249844835875a081a3a1c7c3126248c43a1883505a220e241ac31119fd048608e812100511d0e331847110ce198c3a1892f245a20d2433c66308e2219c21b892f127648b446d868b0bc2068c18887d70bee5c0c6ca4867862e037c33187d386221f4a430c0df0fa74b6c6d74743862e0c443a187d30f851d0e331887508e210dc331892f126224ec916888111b61a2c2f081a30e86219c43087d710e2515243ac66308e2331449888812b4e36ba438c3a3078656c420a8c9090df549c6494869862e3472433c4370bc232b242dc85b19fd21963c28d2890c7539c6834861925e24c4916888125ba201a42fc85b1939007600e80b88c2718ec30948578fb6214e0108dd490a3549c5d5484fa5b62e8a422d5271a01210632f883f920e11c241ec931246220e6a938cfe906f24bc941862e906b4b741034817af0e27da40ac39b07e611b2404d5271859201e4fb95a71b451f9665d95a71b491f4e498888119fe569c63e47c79d6e2df40708bac8f87197c23846e78ae22da233ec1df0cf910ee2b586e685e312ec178424f8876093a01ac29900690f961d983e48c5f158c317478d8ad63aea137c41d04dd03ee2b580fa86bb0d743c6437188820dc2162c44b05891d9e21e87668ab710dc2ad47c1804201f22d3c4270b4d0e5e2248396850b112414247bd884a3b2a29fc66b0a7d1eae20b89a68efb10dc6ab476d8796230a3b3c1ad144d07ee0ed81fa8ec719a442841ef841207ba3adc4351d4d1d5e31e841904a11bf62b586fc8ea315ac5b2402b80561c6a3a2c16d11c1037e2b18e4481a34bacaf280df01a21d443ab83528e87105c90d81df2b611c260d182ae8c274b6ca93875d0c265322383d21913ed0ff62f48ccc847317a473e41298cf213cc1fe80f101ca172c094823887fb19e4279818f0c2204a42e583fc831f10bc0c7821e8ddf18f43a246e78ac62f2a1fed23307fa1d6c66946778cee5a4c3ee951080430c3c01046df8efa1ffa25ac4b50e621f4c39046dd93324752317c65f29e90cfe19f97988bd718f4bc345e38c324dba2c3c6892af204da1eeccfd07ba0a4c83c43dda29e0a2c8b0434986920f7483e829523a115666328c392e4a2ffa259c1e120490d1e8b7904d0522457a0acc20d02b10d060d18380839b0a0c0e6939685e300a42ce80c685c7000421482e3294109be192816d068d05e631f89c482770d1445e893a812b0d048d2402180422f3c04a85f30cfe04ea077ccc51c9a57dc62640958bd200845e782f10be609bc4b4859b03f21e9413287cf10021144b1b8811058e10b416885bd0cfe15ac2c2914d02f21d8cb77961101de0bf4014805500063d8c8cc915f0efe1c243de897913024a9c453825b012a43dc1ab916e82f31f3c408833905a216f40bc8003233245f43bf86df112e25dc3de86fb0fee4652230cc71120e57da07fc86b126a2612010c02101fe17cc230402180420bc633f88328043200413784512c6e03fc010859b12d207e42fa842d0bd21fec17892592d021d8c31787c688c319fc75d972a85e30ce42de867f0bd217cc23085872f1605e43f387f10ff61fdc344919922fa000c8b7919512621dfc37d888105e225ac4b9896d25de25dc954894b09661f0c8c383790bb6448a178d3ab24362dea0bcc49f0dde05e207fc5e901fd04ee2b5972a81ff19fc09d80ff025e105c137855905e220cc7bf81bf08ba156e21c84351a290bc62cd82c70c7e10b44b481f904ca156c3b182f101921d0cb65455b8c7e04bc4c289311102502c69345598c7e1b7209dc0ff0ad618fc4c2893510d624ec46d89311102486c2278679082e18fc13784650bea48cc087830108ba117c324813b12d210d40f18c4481ff008407f8cd50c72156a07fc26f085a0b1c2ac863d130a24c4918872704c603fc178874f2e9115660108ccd0ab600846668985125e4a0c32f856b04de19fc2c185e30b3650344b4830903f2457c36587a5048a15648cc45558cbe13fc2b1855484df17cc137455ba1b231f22acc5bd10221f3ca0696410006043c3b8877f0ab2156c28087070dcd09be010826f2ef61d9c5e48bb116ea159c32f86871262) (ReplayFast.packedGroup 6 0x19742b18da30fa259043b888812d96569c91882012e92143c54b80d1115504e644a93e712622204ad3867d19fd006e0798023017e087c31d865d0d0a24bc91697651276236c4989231110248644d687910272067c00d870728160c445e2419f910231f4a058311171904e632e863b0d0a24ec46d9219125e48b4bb29283059204e43e896410ee2067c6568563004a13fc66a8553095617f4665419f8c761974342893124625d24440892f25060804289921b2d96539c0b2850f156a163a068c0d10aa5006e105801b0786067c676421f862201f2079c63b017e03cc0958571077e087c03e865d0d0624c491895271b5d087e011821f01e60efc4168337025604242b8867f0b061d0a1dfc02301e604ac10f863b0f8215c432e8683125e4a0c1df8a8286b31fec1ac43bf8ee204ac3e0865d2cda5b821acc65d0b7e50ac7dd8fa1150e204c7f7421f81e604ac10f87d31a3a18ec2b8865d0d0624bc916969e843f04ac01185710cfe20b4b1c419182c606440c181e903460d62079c21f08e203cc32e8860843f02fc2388e5301e702fc18b8beb0c761974079868481c74dd4a068a1b01c6087a176c7fb0de10b2631d865d0d0a24c444083be833f2004216962505921134196820b05960994131819f046a59041768fc088e30c3c1888bce877f218c63e4023804621042b88689126224ec44088db117a0efc22f83ad100d0efe45e8023108202fc095807d0ae21a2449d88db107a24c4918865d0c761d8c1df820908e21124453832d085e2154422845f07461c7c0ce82cd10ce00040fe836491870b3443348a7804611c44538023108215c4ba88688917b008c42085710d1224ec46d883d08e20c346c348a78766383244cc4150826365a438c1230572136456a86190c4a0704174824c908302fc01184710c763a0c32e86851276236c5f8831508be0edc6c344bb897658921dfc47100460efc2b8868912622204a058ce0877f11c46708471004602fc1df8e830c7619743428931110211c4ad38dd4877f18ec1df8e830cba226420b92d5086a0c445e343bf90820efc438489986222df21dfc63b0cba1a14497922d2eca24c42168899077e082c0df48998c761974342893b11b620f21dfc32d18fe33c41df94f890e30c445f54841908218ec32e868512622204438458f8aa650ac068c4b1095e163c06848719c1a568467048418c76382466e884129cd20f61db845e800f2974003835c8e530cac37c4471804618ec1f5d5b31276236cb64434591b2244c23842db8826095416d83eb0689067619683bf2cd208d4af040dfa6425b4c0ce402381be008c3948bce8047037c05f802300fa0c3c5f8865d0ae221c238fd2db1a7507ae0d581ea80ff06b439a402381be01fc01140f3926248c442840818f7203ca03fc0bf00fa10ac104867f0e3e15c4187883d088a1dacb1c83130b060a848cb904d0ff61fdc3f387f10102021c03f916f232a000c8cc81e30d9a1ed487b8983006a457c8a682f306ba1de241ec30f017e01f431d866110790b8e21594f1078e082419682e316911c7e31d86610d0a24c4918830f10a1008e06f830f0cc218ec34289312462008c2b885132a4e2dba011c0df0fa618ec3308685125e265ca6d830f0e3e008c96d8c9c909f1a1449888811fe11c7e31d86851262220442792db0e3e0e245b747d3817e01f206fc899062e037c33087d2913f549c6e6483d87fa20f43424899862e396244accdb0a863732449d7871c65215e2b187b903e520d641f95a687fb10fc74e40bf87fa02fc62f42b788721f9420c950d06f60adcaf247e591a25c0a1fec3fd10ae20d420c80fb0fca081c1d6977f20cd1f9641a802110ae0ff405f95990fc9222e21c84351c5120d642b83fd017e0aec18884190cbe1f9433c863d106a09423f2c65f038a17a43f284371a460f9468147e58fca37ec1d988898c7a094243ac3b70766350a41bc3b3106d07163eb8449041210bc1e18285065a166c2fb81cd10aa03540e281fd2dfe5c54014836510a70b341ae47e5882a104c6c74679886a10dc686460b886e182a317c63d2f0e38421fec88910ea02fc3178b770042325c3f28e9b18ee566465884350cbe15ac1fe92d68c5f02fc43a8021111219f4445844f0cf248cc42996a10c5e2f8a429c875017e222433e888b2b32214a445c0211712561467b48898e0619fc43a8021021202fc65e8bcb1b4e035c21d96bc90eb02fc667887510ae02fc09196771c4e1d6c1d689430bd239aa429c6610bd2214c6388e6a90eb215c05f8ccf1a4e19f620b863f0cc610dc34282510cfa473242bc0bf0e063912429c9311276220446d96cf055a0eb47104837875a37623f2c415082e325a3bbc4150c151c0e05f870318bd1cd604283af03d51c0e38182bb017e19fc5f08735085603ec2c18313054235d4042904c8e6b0aec0108dbf17c2561466747038e061f6c05f8e748e070c5c05f8d2717c2198407d80388c5f56146e04613984a2d94ac18bfa817f02fc3178613119e2da2309c0211859069e21a8c4281ff569c61140bf81fe02fc4b48771281a043c32f883708e104e632f8471126222046f095a113ed03fe2b181a70c5e02fc31d861301fe214c20a87351c7103fe31d9677021e214c5f880db01fe04e2309c1a70c760aa438181a70c761984343893b11b624c4440862f0042)))) (q (q (ReplayFast.packedGroup 6 0x544c73d85e90b9617fc6374293a39611ac8e0416187e60582148c58f05220a4c14e906a8523475c148909a831b0c5c0c64031a0a245448cf91a700621bec01a458fa3e241dc14a91ce831b0c44b258f030c1a063418a91730b7e163c6ae460dac963c0c3fd91aa8bd701e40e845cb9a62203c73f45bf876a0edc6f545a182ae4c1a0ebc7f720b5046e333811a815307fc05481d68b1f0ecc6a345358aee125429a42f18db254d429d40ab815615dc0a7418d831a39ca07bc0f70b9618440db82f0831b0634408883306225c7a226c1870441063672a831103190926226973a831b3a14b258dd1082a191c5168d31086e063471b83151b060eaca83418d82161dacb2583cd062a09246c18cdf0a1a382c0c685610c0e5f0a2bec097005114361968760831b0ec48f586070af905f60be818d005109262a18dd0848f091c12488c887db098c01442df9916143445640db89fe191c3ae80db273e232c48083ed11660b7a2b8d6ab2a4d1566332955e86ff27c41bf45538cca13fc2b08a0a8777080410c858b077514ae224827d079604b4b9645278a4e0eac952452798260ec461845138756115a288c42f29d20604135822489b3599ca8b44bf9cae31aa258c0d917e50fae5fc8c4902ee30ca085cc6f18be042c187876b185a1d7418b8b6901b60fac60784b10ca210acb26891a89630424859847188e2036c06c8bf488e32d5c0708b5a87d709c4b78436b9ae219cc967880104121944a5f852727420314ab441338bd231aa085cc6f0216317a005c1530015042e1f589f107d631341b5813329f6042c607867308a65ac411d820b100229b40ea85f902ba492c2ac410b86d6042c099cc2d0ed61d74099410b988653ec5ff843510565594635810b1cad0dae1b58c5e86ff20ac0868a6d0ca20dfa1b5cb6906d627c4621436b86d6303c21a897b185a0a3cb938bfe86d710d4415836a880f20acab243eb98e60fac62f8c4d18de101c5b4897b185a11c41478c0e88e304d462644078872191ca7d8df518590fae6398c5f189a2ffc21c83eb2e4e2da21f5cbff0a860c4461643d781f618f4341437f8cf6114c40084be86bb0ea410fc21f29cd0c1e217880108a619ec9ba96b1281a346c50d895f16fe0904183810d0f3e5902182c4710c7a008c182905f1276236c00d92191c890c1600d83051c4d008e01185a704e9008e05f83eb00fa1974182801b00460d746ec8de70c7a1064203435d80fa389c0d683a906ba1aac46c89131d1d0d7603e863d06ba2f2c82f893310f65cfc2fe8e3a80470dfc13a8337017e0fac03e830504ea006c0e9852b0a2620b425883a922660f5c31e978720be2e246738023126512c66868bbf0c7a04541704407906e14421f5c275145a0c1405f81d304ea006c20385130a560fac2588679106e1362295c1ad03563432289cdd90bd6340a26cc65d08262222258c62f1a2d101e7118d251bf2107c0d483a90cc61df472083eb905a44aa1aece411bce1a3c71f430584ea0d741f58407085e2004b1287d10e320c14b2044afa6ea1364a0681c104d6063c2e54407880e0fac1ae801b017e12bc7478931127648c446d8e450962138e31e97488963117c43a83b3061a2b6a257c07d1bf2039c3c28e66880f09d4a9e83ea877b0ef43e893de87d718f405f801b04ea0d74738852b080d0d7600d8ccf0c7a02fc00d827507d639c482f835d1c8a24ec46d845f0fa20edc1cb8d7486a712bc258835286bb18f405f801b1ce2417c498888106b9101e82f892f245a349cbb28e4487d702fc00d8e7106fe0ef419684270c7a417c49894f9199d0dfe31e80bf003639c482f8931110218f4667835da9ce37ea13ac01b04ea39d2171c661087a1ee4040860d270d03ce21f80f284eb18f4271801b017e39c482f892f132e536c1bf8275040e006c82f893b11b624c491886611c8a10e420c8abb04a226b43db87ad07461e442038dfa84eb0dfc05f801b1ce2417c497899729b6081c1bf84e3003602fc73884450856417c49a886b126248c410583eb1bf60ef419682e31b7e5dc43c888872df60d9400f835d04ea15ea1f5c68f1cd6039cbc68be1019203ec09e80870bfa396a1bfc01b06fe0fac722437f817e006c738905f125e265ca6d8e27003602fc738905f126222043308ccf08c2539c3e48e6b1bf6058c1bf44e38c7a006c23883fd1a4d11c600d80bf1ce10206a6d81ad0101101e217820908960cb4a16950f14ba0d944298234877f10e41acc66125a90d165df80d71b390c761e185a085930eb44b7421f82da4e320cfc42729e105162558e0e823706b43dc924e81cf1364271811b028a129c07383f301e209ac11a94fc82730a0c99340f38f720682068c79b2e8d008e43d807e8037034405f802301e6006c09c819f043e19ec10882b901f619fc2c1863b20be24c4918892f2506197438395272e9226b417f87d10daa590427f883d0ee234e42a983cb04fa0e5c255835915b60ecc8f6421f8cf60ae403e419f817e03cc09c863b033e417c497922d2eca216a0cfc7c3126248c444f4139862203cc01188110cfe160c07d919d0ff61fdc3f887e722de46548cc8003076e0eb43bf86fb0f7e249c4a7840681c710c407b80e281a3197c1a2401b8036217c00d80f3004602fc44a81390c764f9c4988881063a059420c893b11b61cb4ad3892f2506) (q (ReplayFast.packedGroup 6 0xbe0188843005e0e8c01982b900ba196c31e8685126224ec44088db08be03ba019c02f07a600c4421823f0642130c1e98f81089e082c16882c7249658dc010899f06ae0d348ab91012366096c44b889d127a4aa468f9185092a073c2bd81c905ca01e423a848f232609dc8b4402f806200f4144830d006601740fa823f024e09fc04f84c30e7245a482c802f234a1bfc29e91b3127a25249d44033862a0a24284823f09861ce48d285f300fa015c2b5919d09d613d4270918520b200cc8c9423f8cfe16143c6919c80af184c5b4403d8062210c01e805d00974894190403d806245e47c08339089e082c31e803d058e0c443e0924b0042197402b810f024a049c17d82ab009645a4895915706ea0a2c5c98c130496201a02bc44f046e0b9450d92e108ea416488091690616078c4be9269000500f6018863d22f2210c33f832115aa0ae415d8a1b25c2196c3428609126215dc440803d00ae4694a2782338fe60da202bc299053a455c82c8147198500f66468d7b084a5b3460e402fadda1e843d2957300ba08cc217867f0fc6182401e8281005d00f6217844f0416102406a880510aa2dfc1a893c4805f19fc3048509089e1adc374802f00ae13d4277823e805f1bdc2618289089e082c16080010f120d8420782f70e421374270802f00790dde133889e8663100c1fa86e3103900c633f8031065a0f0cb8b81f5060620cc184c67b281a1c64184824886070f0c196844f0416109c42a81fd110e29741b292e100020c0c11b403180620b66a0682bd86022a0a057c2d9015d0aae227820b00421a7a125c56b173904f63d287a10fc2229a018c67f00620c4c41940318cfe00c418b8832806319fc01a832107a200c201ac30f106500c63fb844f006236dc01a82370af6049c3f882d8806b02dc2f982e48063113c01a807d006208dc09382fb03ea5b7460e86130ad60aaa018c035089e0c8421380310fe25bdc201832f143611d40e780558e920c2a01ac32104661a8417d96dd057a3072018c321084e1fc424e807d1436346c01a8055024e01e4018405583ea22b201ac67f0c1100c622792330c4a186468d8a1b098600c436586b10d5a1abc933849304961f7c29d855f00060324081868903ea24bc02a8077132e5b74455957b027a1bec3958035129245b4a189158827b46242a891a0806b260c8b2855122b900c622792330cba346c50d81a3084e207413684030662257c23a934306d20c2c02a863d02c64b84b478685000624bc49a8933132e21ac43d88ab0ad600c43da87bb1ab100c693a80c9027a130c01884eb22de5ddc8ca9199006a4532018d3430a12178c2af813d006245c48b6914703d23e62018c031096a45841bb8206896b4db4366894b130649fc8a2946f22b51276393849d064208cc35082fb05ea0c04b6e946b183a12d43c682aa896b166c25a80d485b30b6450444b383be12ca37aca5d17f9127624e86f48e271cc4a6a871306151e7e21a8c448e5f3084a6d8c2e895f12bc62746dda9f22ffa309c65d0f3d0af615584f30cc215ac3cf42ab991a0aac6bd423f8bc608fa15ac1090c2611c4857425f8b8650aa02bc2b5057a310201ed09d206a00f4844402f805e47bc86e91f304be4782017c02f217e015c3979118805f00bc0f18eb30db91cbe88491050e5e44523a8c3050c7a3abc28ec6870a3a24c234ec67b089e082c919823d26ea049417a96250d391b9e3738750915b257c5fe48ab9726536c5cf48a783f2590244fc2cd27c913ce5f88ce12b0a3752119c44f09e655cc0e796ed0465225635886ad0fbd0b9e6be819305ce0da2404c80918bd1b4632e892f122e493c69443bd884e20041de40338da256fc01994789113344c1718d3290eb159c71e4863a45a218672b8c428a3b220428e485fa39a06bc103485baa5601f201ec03d2d69215e31f863918f1214e23088458bd234a2420c5671a410ef6157963b0e320ef43148008849f0eac12741bd865a10bc0c4953f015306f4054437b8a9e22d202fc6630c7a11bc342892f12620dec44082d525d5002e02f800b042920de6b7969e8e1f170c3874813863a24c21cfc63d073d2046a6d87b9133a212c29f480783c23aa200dcc39003637ea401c4ab1bbd1f4e2b58bb68f8715ac5bd47bf998a394cbd38e4c8f3f2dec2308be68a3b147462f476386da2f3a3b0d44f100514fe31f82010b1607cc29f85c68eb7186430696e28e8f046c5f347038e06029632b93fb014a08923a1c5fd18ad1cb6726870d8bd2394a30ad2311102109497587c9101a03240b1874f194912bea6d8c3a87271b5438640f78726531c30a817b0c3a03da08fc11f18c50c1e25783068b3307042cc471f860a2ffa383cccf13ee336c42b8cd48de3197c2304185830a0d9a2d2d1010b4a4612341c5c5232519e63dc94db123e582a317cc9f29b6324a165c42d07aa082c225832d12c25a04165812c8c232fa4a6d8bc08c1b1fc42e5d43b2d7e54fa2dfc6391309163e4c28bc68677197421a84190c7a1d1a178d33b05e1063618b818d1ca906d60da96d2831b382c188858f031a0ec41d983150246306c62a418d8b1e063418a833b11ce28b4a6288332ba2455a19dc45f11a648c444088d10826374466f82010c96579491e92eb0f92568c16a833b18de2324385875a8b1f163c21b8d308b1f104c22e88d32462) (ReplayFast.packedGroup 6 0x41608180af2a56007c33187db16d231cc75980388207007c057800701d2216c0d5863d07fa3a7482f978707be24bc4988207122e48c4aeb83bd101639f43c8960b0a8e221a074c0af003e08440e2863d102d007e057842f0412001c00f9621287218f40b18c0f1a3a34a420c80e90cbe34b425e833b1262081c4868449065a0f0c928879100020b3412082832a361c8c0d187ad0da103a60038c0f038a1d5468940c7886a186a00fc0af2ae6001ca958c0f19fe2e3431e80c71a5a417c4978933122e21ec00f8d13062601fc67740c7884618f4003952b171a303c3ed85e9038a34cc6948d130cc231c4237843d126a24cc9c388a910f615ac074837906fa031c1aa808505ae0a7a074c1c51a2654ac5c68c0f0e6a031e1898cee803f197422183d1085e082419695d710aa34a40fe88870002007c29282cd00521eb4b31951a815f001c06380af0c7a303c6168bff189a108c21b87e5245a1a2c0d180e918e60abc62184bf0cc61f3c001923f06f256c2074c4370fca0adc0748c42815f031c05781050c7a040c66d8cc5086e3a72081c63d0cfa1efc72987a727ce0ff4bc389311cb2040c70b4105800e031c057865f0c7a31f468e8cff1a5a118419d93e71a52344cac489310f4e0f0c5c683150c2902be06381050cc6047464e8cc5084602bc3eb85f7072e068c64683b70ef9047633185bd0cfa11843964105800e31f42f486f11a51040e1e187d1072e1852074c449065a13e2063c0070b4e031c31e8c73181e379418b8b68818f001c2d38427018e03a431e810319c23a0c9f3978712620c7471c41038c7a0ff466d83e9112503a663e8d2d27ce204c44440c7800e169c063866301d23384230823881d3001c2d380c7087e18f40749787239a0d044fb40e9800e169c06383e90bd2198c230863d2f0e38b2063cc7d1a66198442940af8cc619f421b89f70eee327202bcc3d2a4e308201ecc0b2a4e300a01ac2cd023a141407480c68063195c3b7824c805f0bec141855680030cb4433800106c9001e33f844f005e1e9c003820b037e00d405f8305061a0c443738031024e0bec2c18277015e00f46be801f0b3900f601e8347215e30642588b588063001c017831104ee00bc00387a705ce001c01a83110f82197418286e7061a02fc10581bf089e19fc018940d046e48cc343858314360b9468d8627125e04149258997204211d41a388aa807b4c540ca8a1b009a08ec31189b4806b001c10581bf085a0b1c01787a7089e00f401a8125024e073c2e981851f0100d6188867f281a00d40d3403d8ca6126c0ca85950b76286cb5440318c7e18ec5fd4007800e00bcb1081c8800f00c41768007007a00c202ac22f235d00f601785e90cbe113c3d38123078604f41d1831500ba0c5c3fd87fd0bfa00f456a935d00ad00f631e8685007a040a018c007145a113c01787a7000e048c02a83150bfa00c419894d50e260c2c9c0807715a901563298055093606542dd8623057100c601785fd000e0c542f481230f4e113c09e803126ba2b52018c44f005e1e9c00381230bd204f42fe8315062e19fc41987ff112a4d2c13683690b6e4d0c22d8030827b194c24d819514365c8c2dd41039ab636043598c88806300c46b340ffab0e085202ac123065a1664b8b83770051001e00380bf060a1b9c03e865d027a58840174007805e5884017867f000e069c16c8832800f00bc33f842707a20c4ca0080ff039e5034017867f07a203fc2f487a70626109ca0081cf000e113cb71857b0c4a346c0ea810300ee5ce4b7b840300a909de3fd81a684b720cc0d3c5fd047d0616197818481ff1e9c24d81952e0e17f42c28952800f109c227820b065a5c5c443800706c903be2fe878c805f00bc18280bf0cbe03bc18883171d5e07241838c4d0dde07d2077c02f060a1b9c05f865f041603bc21681bf061e1f0431e8687125e24ec4cb88db01fe200434e409f8f4a027a07fc4af08321bbc3cf845c81df00bc33f8583060a1b9c07f865f041603bc0d3842f0c7a3134343893b08321bbc46d845d086a07d48db8c4283eb0c140fa41a7860a0ad2077c67f0b060c1437380bf0cbe082c31e807d0d0e24bc4cb813d066e3d941b8872f01de0676a6d8c42827b0c1431e851c81ff00bc18280bf0cbe19fc1fa82c7033a0c5c18a8eaf027a0e8c07f82b9060e1864419978f044903fe1828ccd0d0e24c449d888111b6117c62380ff17f1067601783050cbe1b9c166802f060a09dc1e983130c7a1a1c498893b04b6236c0ce8c4d0832069c22e427785ea0b3416383f5005e0c1419083d10c7a1a1c498825b2dc61864b27425b87ea100c36e41f581de30ba0e4c65f0ea104f6017813d07ea100c09180bf066220740e483070dea3f020e4c317017e197c33f8751106621c444a87fe827b1e4418b83050cbe3abc31e8687126248c44d68c4c81df0c1496d8c60813f04f40fc810c80f32da4616958517fd019e3d0873c80af113c1059059234a0a5414d916922ae0bcc4cf403d9276236c22f8d4b1ac20b8c60a40319a9a35b41718c16805f00c42728031041619fc01781bf065a11941e182852e2e00f418192872326015c0918ad50572070430c862504ce227c11a85350c11015e1b7823f09860c84144827d072e1ce48b487e3234a019c9f791b2807b0cb4227820b085e1a94019c85503f9))) (q (ReplayFast.packedGroup 6 0x36420a8ce10872116407885ae814703d42bb80a3029d03c6a6d89f681cb394ca6d8145182103763ae8cce81b318bc64d4041a87654fc3ea974d248a18640c4842f07aa114401996db0082041ca1182cd11ba585c0fc88270fce20a2059c92f132e536c1034097925e265c0ce4089925e24c44cb923129b6015a02fc3f90639015672b8206800b00042ff805500be000400280890312239c31e80970c590226044805500be0004002803319fe08bc03e80b315b234a2059c93b11b65c0c21a8d12812f24c491888391a4d022602a805f0002001468e80678626022202fc001000a0624108805f045e00cc04b924511ce18dc05980670cc6211c73840b38002491431b843710be373204bc001000a00cc117805f00fa18f41088067886e47340d789f6806706242178209065a11240198d5080bf000402a800507aa0624217805f062e54fc2fa81bd01ca03c418a8497065e257c04b81ff01b2357a02fc001000a5a0c05985f500fa019c108805e80cf114440083d5031210bc104832d050a3544b7f8066816700040028055045e01f40598089064102ce108831301662b6472640b3925e48b472b8e5908e627da044c3d503125ed4a1d87d52e9a1434b6d80410c0e02ca02fc6630d0a24bc9168e5713ed002e20a9338800b017c0ca805f193a017c31e83390002076c0448437084a198c101868507c24734498888124620d6c10a82170016202c406817501761b542d180050ef6255428084ff0ebd022602f808917560c5c6d7405f80aa017c63e805f011201545c683171a3a037436b8d3281bb015402f8089171a18f432f8d2900aa108400083171a3a1a1491f892f1262245c44092312ede5d5c0c2880d01ba033c0b486d50f26168c52f875308ba17d421a8d2d1a260d4c0d3417d845615342e4405f8c7a0224211805f16f60c5c99c8cc480bf108c99c805f17ce02be18b8e4c80bf108c331868512622204918880d26725d5c0b1976f05aa033c06e87532ee21b543c8892f122e48b4101833900021e4c0b485a302fa0c5c0e48e59087e4e1c963805f015d072618b8aed0bea394c72b83531c2e069e38485c882fb080c5e783d5084e221ca7c963d178902260e481a70cc618f4342892f245a00040958089193205f464f843f270e19643d681a30ed2324c0d782398bea01f20bec6630d0a24bc48b922d040604ac117807d1cae162c4fb88b5055e068c2e4854d05c102260e481a70cc618f43428931125e000409583d5025e0224117807d02fa0cb41c48449253636c20bec6630d0a24bc9168e5702063692044c1a7025e072431e8daf0cc61a14497922d025604bc0be807d1cae0004189856b022a0b843d781a3055e34d430380891b3507260e481a70cc618f4342893b11b61fe4ac4892f245a04ac117807d198a395c41689f72e421c62117c5f5000105f600087db08c605f20eccde51ba907260d395850c7a379467041a7832a0154ac28c7c832b015467f4185a47a5dc463a417d8b6a366209ec56b0b6504e60d7877c824f0cb4b63810902f903660ec80d900ee1d82084c20f118503669a196dd00ee07649c0801128a1015608483150002042405083d50572189c56a870b145a113c09180d90416076c33f860703e25f1441990592326049c3f9805514ee4692093d10122f246cc09382d300061fac8d240a195aa0ae4312812301420a9c1024055a1aa0d7c1a8840f294a053c17b92a300a9049e880917923660da43bf8939288e45a48c293992f6613248c941098212049ca06409f8f42027a093c2bd0213000406c867f0c0e20cc11f40d980020f3c2ae80012dd200041e7844f2a8e0c5c06c875b2489036600083172c0601f432e867f027218f407d858302121dac34390af232e24c475a9231027a049c06c886f1961036606c8344827b1f1c73a413980020c5cb01863d027a049c4fb8001062e17fcb01807d027224c456c8e2c827b0c5c2794139a462220400083cf06260c5c33f95e50f924bac91e874f02c603243c88369288e123429b412780fa001e3dc843d270d00060008311000219fc1878007037e18a47bf88330e320bf4124400780021f0432e811d000e049c373863d181e1a1c431892e824f0004187811d000e48946078c4d16d204bc5ff411d800204741888021100210b40038127065a49347bf82af0e3204e41b3412780020c440038001061e1f04186812703560e7c31e978705c204545dd41278c7a417c499893b10f6236c0938d09170a01fc672412788be48641db8ce2823b0004187867f1066164433f8001061e20cc0038127023a16f40d581d32255049e0038889023b00043e083110001041605f865f18ba211c614410384061a14497922d087e4b1c9c3834f0e1e1962074c44905060e82057c701246248f43bf9231084a579491e835b11921b5439f87288003001c0008305015e303c1cf8c4c815f0004182800718be303c6168663062e1b9c96d401f8a8630b2000c001015e040c00f863d189a436402e8b68800302bc33f8007020650e40c0801f2ae610bc104821101d218f4bc389f708920cb41e1885503fa00041b282cd00520a0ca8d87190e46068ca5c88330f5a04b43f58349269a09846c34103803e02bca958103020a216c31e8b69023a3194aeb85fd1886315c0d78573090d047656c858d125e31cc91683bd10c1) (q (ReplayFast.packedGroup 6 0x69a0dbc71d15b1069e2ff80a117ce048431c800a8243048404d81a6836b11443e89242834f17fc6944121800a026c0508b8d0c72341ca89848b132502860509591024218f432f80051c9a21246f6414f804a3932090c0a1034e436c1fa841111ce05ecb4480f90242053c2af863d2f51069e050959121b60fd420888e702f65a2407c809b0242053c2af863d034e264c4898d290cbe4b420a7d3e50afa053a0d3c005101634a43cd8d0682eb026c67f4169862a33ba050c0a102d205d46628169814205a40d38005025e2edcb9281b38bfe2f9a0d3c09b19fe56145c6416982d2069a0bacdaf2b0a2f3a0b4cc9d1d362dea0a1c7d102c102862ff80a082730e9409c40a181421d6404d8d1d0cc61a144988881028605a40ba4143998a028605081430142026c42b81a70c5a24c449d888111b64a7c0a4831519d1069e04d8c7c830f48b44cb85148287198c21b81430d9e10dc33184130d0a094449d83b111b6061a050c09b014218fc20b9339000a341a0c3c437062a5c0c6404175800a37b20b4d29f1c9905861e68823089206d4014413b827607dcb20413b83ee1a5a07ac325074a4c6a06dc2130db21ef2050c0051959026e2ff809b01b623a4050807b01ea589c03e865d066e03ec09d92db1b8d04ee7108afd1c7d03d604d80db11d228b403e865d0c7201ec9ba81a3281a03ec340892f122e582c3d683012c81036e0b0856b01b6026c03d80a10d2201f4002863d01ea04ec20f80e5243a24bc49889972462536c4068e210eba367a0b0c0a101b6026c03d869100fa2e9c5ee95271312265c072861082772ed46c888cf1bed03d65f48dc9119e39b206dc0f501b6028404d869100fa198431c80e501f602cc34040e5a47606e41e680e50c32061cad2822081eb026c03dd68900f606cc351820480f7113c2bd823b02f601ec311816081b7028406d869100f9036e07a80a10b16197437e80250dfa00145dc8d9701b637f207ac0a10136001432f80f50bba2f440b48dee81eb197cb4480e50c7203d4012856b0ace181c5ed40f5800a2264af48de281cb48ec0dc86a68143026c15c8ad50246186431281b7036609ac174844d0051026e07a80e501363a446d480a101ca2f9c083d58519a903d6072809b0142589c5f38cd51b8e18fc74384351c5903962fa809b08a619ec05080e5020e01f432e8ad9125e24c448b8881253e03d40ba410781ca331431c809b08a619ec050823b00fa068c09d40e581ca028403e865d15b224c44408107253e56240cec0051b29041e050807d15b224c49189513014201f456c893b11b6026c0028c912e0610d4b138ca081eb08ec0d180f481cb02845f58ad9126248c4440800501ca4a7c5db40e5aa262dc204dc0e50136041cac28dc6820f026c0508be681cb335404dc0a10c72026c0728107253e22044988ad900fa580c0c2c985179d041e0838661033a05d40c281b92b2a03643d6807d0cc22b6493d853e833b0014b018bb12b0a362a0c2c005030a0674ac28d92833b19840029589102236220c2c18517d505d60028bb12b12362a083c005020e2204498863902ea580c4c28bd082eb0014083888112622b6403e40e5813618e4050819d037205d433081a7253e05dc43f88811136265c49883b10e0a1a1c3d680e5049505d631c8005020e05d444088d31262261456c807d029211e45cf419d8c7206740d3847d253d069e21c8639000a06547438d94833b18e400281071102234c49881750d56163a0bac005177256146cb4107a53e2ee4ae58d9681cb0f24aae409b81421a4403e86390cbe02843428931246224bc4cb800501ca56540dc809b2a26041a06cc3c501b1041e6578ca302ea0f140f987ad01b30bec1ce409b993a001405080d90cbe1a1449d88db013610e4b81409b8292565409281b9191e599404d83c90af607fc027876c81b3036464840e5800a544c65794db1941036665781750551028651680a08157536c91386aa814302ac002869101422b54091870b034606dc0d980d9062e18fc00280e5020e069c7158e671b863924206819c834f18fc0d38e4f037638fa0d3c63f034e4f9c4978931132e2204a6d96cb1b3e038471041a79b9238bc7368435033b0e94b0041079bb6380c6ff8df7087a1ee42b192c481cb18fc32f8267029e157c343892f1276265c46d8107082e19240728e02820f393c0838e1281cb1aac0488e2e81b3329c66b8cb319a20c9498d83a5062e32fa055c31701b22b540d981b703461a4432f870b0246028431c80ab034e067407281bd107e4a7a0dec005106a364a072cad901ca24c421c84350aa9067644580e5882e18e496a40ab8cbe18e400282670156053c18a855f0d0e03944989759110210e421a929f1bc5036618b8ad5036606dc348870b0246028431c819d0cbe0014133814f062a157c06c8686837719742b18681125e1c2c4cb965a834f069c72c8661000a06ec3488e411b5608642b1957e83771a446f441a79cb200140d3865d15aa1c2c0d186791c220eec6cc41a78cba1c2c4088dd6833b1c1c6704195800a2eda0c2c65d177220445d7413b8f86197409d41758ad62dc20b4c56b004904ee340892f122e03d60dd960a81cb197c07a9293132e245c0724107a9b6394a07ac0051bde358470c8db1064a05dc20d8255074e04ec96840d9998a24bc49d899711b6) (ReplayFast.packedGroup 6 0x840a180ef18ca0484a894101836e3192077c02102862da43c28be70136015407d802102862da41d9878517ce041c31e867b08260ce433f905f126224cc918887b101620343a78191030617f407786d90b0a4534176833e81f703ec3e0865d0042050c02a84130cfe18f40c58149249204047598687126248c4406874f0b6e09d20a4c7c1031618f432e82150d0e24ec46d830d029230720c5c63d07665d4482f40fb8042050c3e081b7244a041c63240218042015407d818b171a0a640e4c3b31372117a0c5c00b00aa062c7598a7a8317203c04d40fb80420154912810701f617fc60740fb81f629ea010c18b0042015409e8865053104f631e8437027a002c5f383e516d1062e03e8055067206dc0c581c90016203c632418ba44a197402a80fb0c7a1a1c497922d036e34a4a678be680ab062c2f4802300aa092c0dec7851c99062e02a8a2d00aa062c0118e53004608bc626863d20be24cc43d8d1d062a357c1da81eb011609da0c5c0230c7a06f4342893124621d9202ac0550bd2015401080230555015602a8143004619fc03e82a903162f3c626863d083e0db44988935246223d4406874f0306120424888031c79062e0118240830704ec13a80fd0316060c143418b92ea17f431585852c69050e0bf800a80ab0ad42f4802300fa0154075cbcf1a3a09846264055804606f403e82b50caa002c0c5885d086218f4afe822708761a1c075892f245a050c02a8d1c856b008c15480210557002c726878518990aa601181a700f90a56912800a84db06dc5e6426b910224fa0cac56719b6179c66540bf9082179c69640798016308cac48bf880470c5c187807900460cdc02b800500462eda03cc0230fb601f401e80050fa60654344892f245a5a7c6834057800a32b4ac28d94807b002c0028c3880473a441878023007a1f6c03e8057105a0c4c31e905f126621ec41b8cef04da01fc1034023807a0ce402b842b0046195c416831304fe08445ce8b8d175618f41da82552f0e470c1e389f680af00f40ed882d0fb609b403e81d3142a44ac0d58c7c807b0c3c03c867f00161dac0fb80bf042a01f432e8687125e24c49169231007a395c02b882d257a160c180921321c6045475a407980f2489403c865706260a640058eb30fb601f441683390cfe2da46168c1d036e0db412a8c6504d60a5203cc30f00f20a9e187800a85470ce42ff81c8853f54ac00f42998016303a12bd63304ad0a564978931245a220472b89f72b2e368a145c33d18d50a160b88cd4850302b4112427fa676531411342778bfa38f213ac5fd23f909b622383c7257a1f444d594f084d754cc31282f10bfa4d5a130c63d106d07fe25c94ed0d721b7a0bec425035608042c5816f2d9a238443f922d122e15640be95ac83eb162c2a984830772241203ad299297601d411b4105845e041461c83110009041651680f5820a007c4738163166e54ac2de822f15aa068c1088c6501ce03d2082c105045e0c5c6264105845e2ffc32e822f18e610e408c84bc803f0c5c083822f189a08bc0008107187208bc0838c5f045e041c0ff863b0f2e007a044c001187100961d88c1c803f08bc0838c0f045e000400d801f05721864a63865b145a08bc08381ff03ee04140fa86870112039c012401f8622041c1178c5f045e1c7c083801e849708bc6264025820e07fc012810703fe092a012c107004a316a128c67b0491092e01292db184d03d66358c4d18e603d44fb4241820e3132117c311001508ae72697251bd904fe3a6813e829f181c32f8875029d046620e89312c5e24ea08bc54f0232045c45a871b0b861e0c2c941278782049a040c667010103de32182a281c703dc07141b5879606d2018d621006108662158702842f1ac429540d18c86034210ac6e7021507fe757810a814b10ac052402383b6008a0fbc63d02150766168800a823b076c08e419d83b609d2083c1db060902862758528813717a403e400b8bfe026c6e381070c72026c005819d125a02840ec8baa833b026c083819d193a05d620e81fe820f05d404dc215013607dc0058107125a39f401c85730c0e397204dc1f7013634a2083c1f7020e08560fb80a117cd07fe31c817701fd07de2fa80a103ee002c49686390136001403e81b72ed601f468381031c1907de0058639013607dc0ff87db109219843318d3283ff07dc05081b700f907de05085f5000a01f432e8cad2b122eda07fc66301fd028618b800b8142002c6d741bd8cba198c68c40a18bea02820d3c1b71c9902862ff800b1ca6002c726865d0016028431d809b000a162c68e82031bda069ca9392db0a16262201cc663007102860508e45001717d4303800b037a07dc0ce866303fe36d42b680250bfe370a0ffc00b037a07dc0ce85ff03fe06dc6d941ff8ada18ec52541f7800a002c0508d8f1b7a06dc2ff8dba837b002c0ba41a789e2549a090c4671325002e2fa85ff0016028404d8005034e06f403e8d050242265446d8315029233aa0f9c1b7171506f62b181bc839334a40db8d06837b197496d41a7834e34920ddc3b105b5002e31e800a834f340c0db8d228243549c4d687251a0502862fa85ff014201f409080051c9a06dc6f641218bfe048404d81a715c606ec497922d299e24c4918800519e6544c67c41bb8b7e33e20d3c12101422eaa090c1211d36))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec0488183078e202c499887b08560a7c32b811d03b633d4043831304fe33bc05b83b503da0d0c82e4091878e00943c2842b0886007c0ce8657023a076c69493fb2cba24a43f380de807f004c14f80210cc2007c012819d007e18f420f868508de24c4918830f10161e643ca8091027a060c059807c8123198431e8685125e265c0128bab0ea627545c683fd2f0e5504afc87750e9500fe009829f004a1e145f340238046009201ec3b5010a095482e87fb20c5004e01e870d004219840128091025619fc00f819d083e11bc3a7863d007a20cc47283fd1a3a15ac70b80132e7209d427e85030a0a126424d8521025a08d47fe914104be4852009c01f004a067407680fd0192198431e8685125e265c11a83551abe09f44c697430026540401f4091807a2f3c2fe870d0cfe007c419863d004200942de88e507fa347422780e7028a015603a9192807b06f401240398042009447282068043009431e801f03b603ac14f8039004200f4299813d0ad6197c343892f245a34ccb848e38807b009431e801f20be24cc43d8e3900fe0c4c6c34021804203aa01cc0eb053e00943c281db004200e429985e9024d00e601287850c7a007c0ce8127030620dc6994021853e0082012c099004a00f401c808901f6310a01cc025013204ac75980990c7a009402a8661189a00f409580390d0e303c04b813d00f900f602a80990002009401e84390112041408188d324621bbca8985730e86319201ec105007a009404c812b1d66009404c8055189a02440958039181e04f40c1810100f9060e2158632820b4894048c05501320004012812b03ee085408280911871041604c81f700aa1984012812b042a1a1c4989231101202641878c4c82075c0c081845c80ab015404cc099020a1b5c005817f02f30c3c68e4105803e0264005817f1a65026614a80250c7a379486c82030292002c00f856b022a2614aea892f013213fc1878e4681334a0c32e88b50b820262012c025045e04140bc8c0f057631aa082c025045e04146078179873e0094117829f1899040e2098c1e804b2da4104800b029205fc18781790306061421c8103170248940df863d17061ee401292c4820705240c1863d0cba040a0c2cbb1170a06fc9158bba8307002c1878179029205fc104801f17722e3c91281bf0c7a2f1c0d786fd090d05e6005817f02f200842ff814907f607ca0bcc1490bfe09b20a7c6312b410526005822f0f81050ea898c64827b580c10c413b8bd2007c7414127803e39f2090c5e918d9047e135929e8213007c7064107803e3382075c01f1cb1015e1178055803e31ca011c01f244a0672010cbf1003f007c002800100aa200400f800508a258dc0008021004608bc3e0865d01de03ac02b83d7244a1d8c1b68b7b171a093c5ce40eb861a03aa077c9f71a262f140978e1681d724ec46d892f245a395c68e93e119dd015e00f830d000901561ea809f04ad008621683c10212049c19694272d8e0fb200fc01f00aa00845168d068043197c01084190c7a10dc96a40558042007c20c863d176e0154005801b187203ac68387d30cbe261496b893b086a236c41e845f1a920e8c02b82110cae27dc3e8955d036a071c0e083f3050103ae00f8ae3176d015600f8bb70042106431e87c10cba0154656884f025e37ec68387d30d0e24c4440923125d6486c27189ad0192058c3a7879101d630e49ba940d067605e40928de11c020dcc11a40eb803e1f0401087d301d62bf46f040eb803e2edc02a8cad004204bcb138d0680ab1f0432e801f176e18f401087d30d0e436449d8d0711b605fc61c883d061a3522010c01f004637b200fc021003e18fcad18021003e2854011870d067208aa00fc0550042041c00f80eb076603bc09180351f82068c31e878519aa04ec2f48cdb20be0cec498893313ee48c443d811f038208d427181e904ce126c3a78a0481df007c63e801f01d6104c01083b30c7a1e1466a8663101e56c446c8913032a1a1a02ac02100aa0ecc07793750346048431f821e8243007c010813d00fa17a4090413d8042062c02a4133aea212f2090c78519a903be02a802101de18fcad140ef8042015400f80ef00fa17a407787c10f0a04f463c40ef901e31f202ac023004218f407595a1110224c40c2402180aa28b40104055824203bc02a8b690c2e0db202ac0ef00a904860778023189903be117800b0f82008407781212c4e06dc09985ff1c5a0db408cc435023104ce00587c1036e06ca090c22f003e589c5bd89f701f7175c1b640ef804617fc0a740eb8046007c66240258ad63a7a010c025045e303c01280210cc603ac2bf84bc81d708bc02ac01f17fd0096010863d004a1f040058b6921b20a62012c021004a3acc53d8c0e804b0a8c31e90d9004a15fc9f34025803e2dea010c0230042092c3e0800b18990086011824b0046069c2ff80ea803f00845168055003e0ecc01285e90cbe03bc320875681df01540c5801e804b007c3c28d29003e01541d98663086e1d5a00fc021145a008411780250266008400f8657045e531c14c86631c363192012c021045e015432e8311053210dc18a80250ead008602a80ef0392048404d81210042050c07d805501de18f4209867f0cba30b44bd8c5f02763acc96c8687086a24c410392310fa209442cb880d03f21d3c24c81828243) (q (ReplayFast.packedGroup 6 0x3dfc7c088668027007c699800b000208bc00f8013003600860058005061e03aa009c63d001600041178005061e004c00f8b7d18fe4364663401b825e2fc2005c00b062e008c01086d71bd9002e01080230cc20094015800b2b123652005c30f0c7a002c010801f0cfe20cc01780230cc20094212801b0d0a11bc498874f110248c43e492eb247a058c06487910426124411f402f8bfe002e012863d0046198401080130d0a24c444087c9005e0c3c00581c32b1236442308c1e805f00940118661004238042308089004a18f401186610d0a24c444092eb084a11bc3e49231247a008470085a32b3a143c3a087930daa07643e98ab51bda1d7c964877500e500ae0108bb6804b00840098cac80470424010c0210046009401583170cc218fc342893111024a7cad0822f003e00e472580f50d6631242f48c4a804700dc01080230c7a00bc40b802f0cc608bc0098bf70c7a1a1420f87e9062e2fe2017c663040618fc20e817501fe1a140b98167005e24ba011c0370042198c117801f004618fc20e817501fe1a140b6892f188a319c9168e57024100e61118c06806f008401286610056080431f841d0d0a24bc4988881253e5de40b98167005e5684117801f181e03d42f68c6a805f265c916843f069e1964aa095f9048e045a015c021062e0094015863d005d009601080230c7e053c02b4021804200e42ff80250cc200dc31f8685125e24c44cb88812b4200f4187809b003e536c397959716bd00f6330863f0d0a24c444095a11276236c49789970026007c01e8e4b0d6601e425787c0806f008404d8039004a18f43308685125e265c0784025804217fc01280370045009601080390bfe009404d801f142a4f9c6228119189d0096009841f003e300466383b30c7a009201cc021002600fc02980390c7e10741e380910cc21a1449888812462568406997790192058c187846f247a11c43a78791012e562406d8c24812f2204ad08b688123008401f8053007200de1878037013500e600f803f00a600840118661083e0c3c31e8685126248c40488039033a0f1c405893310f60c4c04b94cd076a02140f683430bfa02dc82e409780263232048c01316f5014e153803f8042007c33f825a807b2d843558b5e8073004c5ff4037803e197450a8b6b2b1230ba010c63d007a00843308685125e24c449d89971102236c01c80372b424a7ca6d8c3f0016392c156830f1c2500f6009863d0042198434289311276220446d80392b425de494f803d0386392cb0d82ad184e0c3c1f5403d8c7a0084330868500720a9c111863d004219843428931007248c43e68e4b079a15ac00f867f106612348f74039802633547218021803e00e40108149023e39f2010c0390042197c01b40398026007c66b8785036e052460040378f820524009863f0d0a24c444095a12ef24a7c0e19589184d00be21c841306b100ae0098cc4804b004c00f80c71975008600f8a150041008e00981068043047c633401380560a7c012811d0026008c9a3863d005e0efc010402f80560a7c01b402b80561b5c010402b805e004c012811d005601f409e8dec805700ac0108039005e004c012811d003e06741718037030615ac93a80c906aa0c4c69e4039805e004c012811d003e06745d8813d030601f41718bae8057008436b8025023a004c017844f0056007c0ce865703b600dc21593fb0ad649d449480c9264208dc0878587010a0c4c6a44037804a04740098dec805f18f40098025023a00ac0848de5004a04740098d068057004c012811d176d00860098025023a0422009c021004a004c1d98455003e067433f802b005e20cc01b80390f6e2364489803d0b7a02fc344403d8026009401c87b711b2244c00f819d08aa0ecc015802f0cfe20cc01b80211d1e34b201cc01f004a06740098455076600ac017867f106600dc0108d32806f039c4739179062a56aa017c02f0bd200aa017c07d004a197400983b3026500ae0108013004a00bc01586610f6e23644898c71006e0aec6944037802600ac33080250766104cb898771005e115408e801f033a076c33f8833006e113c091823721b6239c8bc815707ea1b241c581d4806f0094015866100261edc46c891318e20084694402f804a00ac33080130f6e23644898c71006e1a22015c0250f0a049a010c013004a104c331860b040e007c012819d005e03e400983b3082656c446889970cc600aca8b87ad2e261dc421b80212182043cb76877d03461b1c253402f802600941d984132b6223444cb86630056545c3d697130ee210dc860810f0efa068c305880f045211543e080ef2cbe0c82015c021004a004c407813a8043009400983b30042104cad888d9122623440c386888043009433180130766104cad888d9122631c40934013804a1e1401f80130042007c0ce802b10b604f42c68844805700e400f8025033a004c01e885b005617a4048402b8026007c012819d004200fc20f846f078e18f43308685126248c4405892f132e48b42218203087e0d3c32c95412bf2014c94d835b022604440d287010e7e0ccc017802b017900f60098021007e009400f819d061e18f43308685125e48b4215829f0cae04740ed86bb0122060c2fe8097062633bc13f80b70079025e00f8025033a004c01086610c7a1a144989231083e0c3c01f892f245a) (ReplayFast.packedGroup 6 0x9c4215821106260a84032846d002a02cc00389f701ca008447287b9075e0214011907b2dbe22543f08323103902ce18b809b84e2004a00ac009062e01f4012940d26ea01c409282f5143600540ea4065862e09c4024c46b0135002600493f9088a08ec30c9273018212dc02481cf05ea0052004c31700fa009421581c700125b8c30c862724e64fec02482350186589499080650bfa5a92032c1c700125b8c30c92730382167404e876b0382071c04e827100125b8c30c92730b3a03d418b81c70012070404e827120a2160c86791970262004a004c31700fa00940e081c7013a03ec13880092f6a16749ad83c701ea1dac027d17320a2078c87d4009878e10ac222846d052e089430f81c700ca0c5c03e802504e208240598319272600840629321009e0bd400481d6818b089430f81c70382063c25d40b3866e10ac0598297044a18dc0e38065062e01f40e0809d04e21dac07a90b31ed6465c05680c701be03bc07686670846162c16f40b3838e0c5c0e0809d04e2160a00ac4450856082405996e30476057400a840f0c3e4fea059c44508561864313815927f502b62b280da81530cb4a9f81892b5210bc054409b806e004a04bc01f00a6039c0698005049e0082044c4192a0d008e01185f90166341c011808929a62eda044c0c5004602cc6838e010112383404d8e070b16025c61c82711bda02046f085170862365433a844b047607040d196b108721944321897b2e0637ec74488d10ede02b43a78917058a08840398051266637ca062ce010112383404b8c390136381c01180b31a0e19d4656816f018a2edcafb887f1106180448b887b1be6046c0438de103ce112c9f840c5804602cca698d068113025c61c809b1c0e190c01180b31a0e19d44008453105604343b893752d6203fc3d18bb702ae1c5430080c51bf637cc0448cac81ff04ac0598d07004620ac08682ff08a6200404b8c39013619d49ba96b10f46055c0628cad02de18040348df3010e4092062c6750ca20e4415980c5266103f633481ab0d7902ce0598ded086e026465680ff1872026c07e8e0681ff026401185f100ad03f601193d7111a2204b6794d8816702cc18b8bb6800300040c640fb8002042a07bc001071d03d6000964a819b000406640f180022d0a077c00117bd03b60008be481d7000472f40e7800239fa072c00118dd037e0008ba881b7000473940d3800238da063c00117dd02f60008e628167000470580b31c1a4b3c3b88d71105e02f41878d94817b000404c8cad0c9655c444288fd10fe4a0c9168e0b0ce60454b84939f1bc237ec3ee864f1c0e1a6c23f85751be502ce0008e0b016630e42fd8e01013232b4322843f061e3654b43957081670004705843f013232b4b22888d11021f240b794d88133000470585ef1c0e02640598e0d2456378405e95311bd902f60598e0d012e30e421f80c727ad026605e8bb7013237b4a6780c78166383405fd22d11a25b2205ec0bd062e37b205ec09b1c0e00047058651298e365420a80971872273c1db83151a9102ce0008e0b0166101c70340b3800202cc7008e0b06d637b404b8c39105610dc0d087ad00f502ce00085f91c15026e00085ef1c15026600088311c15025e00086051c15024663f8cdd2eca3002044c16f03e901e6415807900f71144a5840798c42556a039c6650b1635da033c65129d1015e000860519be39fc2ff80011c16066473d40538002337a020c6670872080432587e5245a265c32c834f2bf255042e1837a807b000421940338472009601280330886491418783cf2a8e186401e860d246500f60128033061e019a019c001004a55641ea803d0066491430c8041089e48cc2e5809f08650106000803d004a55640198209008210ca019c001007a00941ea9559175200cca1d953f089e49145ef80c90c3213fc91985cb0f22181c655856117ad00ce000803d004a00ccaac8ba91786014c5f7857128762f7a029c025007a0824020403d800200941ea95590312082492c803d2a7e491430c861d08660b1c1a592c305d604fa01ec001004a55645f640258c0a0092015c6750a3500960008e0b000200f4015842b062658140298779125a004c02b80730cae4fec0b18025040e0e9c07b8e7a804b000420f8d551af200946c2407380021dacb25807304aa4cbc14983a71c4901ce0008d551b0a15c46b940578002107c6d08dc51ba600963cd86430049014e187802a807b00ac21583132c0a0c3c8968779002600f401f805324ea5a2407687e702c1014e0008255265e592c3b58e6904aa1e6c3f891c8807f0004aa6403d80020c3c6e84037800208b2015c037000a004c000803d00f600aa01ec001007a05fc01c88cf1ce500f6000802b805634c201cc0011ba100de072800500260004698841f2c5500be25c871103fd00ae00084130cd204e471b4025ad56202a011c0011c1500860008d82803f0004698401b800218145f6401380022fb2005c0011cf5001e0008e84800b3954000c01b0dae006c0058001029218f4003800b000a000418780130596385a00dc00b0002052432e8021003610d4360401b8016001400080130596007c71c40138026002c00081490cba006c21c86c08037006c00581790009006e005800500020c3c117801b0026052491580ee8037002c00282c7061e10b400f867f1066))) (q (ReplayFast.packedGroup 6 0x43ea06dc78b01b6134c262908c81b7420c26691f6813b18749fe407f80a617bc66d407981b601fc7228079084e0f44418887c80f3036c03c80fb013a01fc72281a32f46349c0d594e0813b01fc72280db1062037473a809d1a4e19bc21f802300fe391403c80fb01b61d14667842b0cb2223c46094e101ba39d403f8e4500f203ec3b394f11c4d027601180db013a534c009409d81b601fc7228009199e01e407d85b11106243c2fc8e6b0f36034404e8e712b32389a06ec0dd004601fc72280db01e65e8c0d1836b199e192c03c80fb01ee0d7471340f780fe3914a9e80f381b601fc722836b199e35c43d6807901f6349c06e80230b6221fc45f840b13e2389a06ec07f0b4e391203fc0f31cea01e407d807f199e036c06e8d270ca235942a28125049a008c46294de81bb03cc73a80dd1ce201e407d9765101e48ac91680231c4e2344239883d1ae903ce06e8e7100fe333c03c80fb01b610644f8837f1c4e349c06fc3ad139d01fe06e807901f6036c73880df00fe349c21b80fd29bd037e06d882b01bd01fe03f80df9cea01e407d8d4f0046036400984390c963a1c6df842d1ce2105c22e955511a61ee418e8e2680ff39c403c80fb01b627c49be8e270f5a10d40d6807f0046192c17c407f81b627c471380d9002601e407d83ad058636fc20b8e71035a5eac73587a71d2a058c12e8d7500fe208406140dd8bde036a06cc07901f6036c06c8d270bde17e43008e711cd6363472d40d9a9a6036a061c4350a2501e630280da80e70a14011401b88721362009c01300e6234c918801b0046544c079401b80e6234c918888111a2265c00d8bcf083203645c689d50672030c5d5885117c203745bd820125d61f2491e95e505aa058c36a8753089e01e45f884390cd60fbc40c881b02aa1e0438086f30df225ac195879d29b605bc5f5958d16d101e600d801300f2237419040dd802603645c6867503dd030e03988d301b22e34009842d01862f14354831d16f5030e06c8b8d0026030c1478b7a8187006c5e78435018610b403988d3110223444cb801301b22e340f292eb0e9e0324b08826504c600ac5b496cf17ce17a45f594db00f22fc2061c42d00e6234c918888100362f3c0618b7b0f9248f418e81630f222f1412e83ab1739030e06c8b8d00261aa4aac8bc5075a2da2039c01b179e004c0398bf113e22f1490c80dc80e7006cb648bce8037037c011801b16d203645c680132f46068c2fc8be701862f14acc8beb01a2242c48b860100e5030e06f8023002603645c685f917ce1e6c0048b7b00362da413788bb11fe034406140df81b22e34024801281bb18145b440d981b2006c5b440d981be03645f580dd101e2f3a06ec0d917d619a406f801301ee2fc46b887ad08ee037207bc0d917d6037c21f80f716f6192cbc240f781b22fac06f801311ca2f14077c42b0719037e01180130c0a037a039c07317b1037e5b480ef0786037c0d181ab17d61f5ca2a40ef96d208a40098bc501de2fc441580d903a603da077c0ef179e106455f40f796d203dc5f540df81de037c5e740f7835644aa077c0ef0026181400988310452067c2f781d281df169c5f8843f0cde0f44009883100362da4077865901b2223c5f5884b01ee2deca9694dd0882064c3a38bc481ef004c470816f01e717e45f340ef835206ac5e2838117d5037e06f8bf10cb248b44688387076e11cc5ce40df93e2004a06ec9f1178903662f78012813b0274302929f110622e4137828a813b17bc01b4057ab1a015a04cd5590ce6114c1bf96b10061017e1e1832d11a2017c469406d9b9a00e430286010bf230b46dc8dc700da33fc0408c9d007202740b1817100ce026204ec6690356162c0408c9d013a36bcbb2888f1096172443d888d121a079c264851e813b00e4418842b06d653c46ea80f31b450206334864502f901b601c86750bf2371c3008db90c0a30b46e6806d193a00246d780811baa0dfc22989f126ea2a1c17684a92d62368ca5a83ad11ce01a447140818b16231404080230d52081a036c0390bf2371c3008db90c0a30b40b7806d004610943e4887f1106265c43d809d074603645d5808703ce068c0d697a31b4636bc4f8942d1baa1eb4333951681b3534c01c409d807219d4bd581a3035a180c6d1406d807217bc2fc8dcd0332371a024c83110850096187831301ba00fc01c80cd004601b401b804901be0c3c12a9147074e036401280e501a6014c416809d1c96001c26d801e804b0394012820681b303d43b59150813b56540dc87e701b1009618b80250cae01f49fd817b039a0272076c5ff001501b6187831701be012401b8469006e01b406681db006e1fdc1ee934305f602dcb5384f501ee431a036c1db01da5ab403687f707b903b63fb934280930c5c02440df862e012418780c726765304a62944301ba00dc234877901be008401c80530046035c07681770016533407a40eda14a428c14e901a81bf0c3c0639443298254d4010905122e60a748cf40dd862e004a063c317019a004a062d0f1208e36dc77940c38bde2faa060c6ad1d7d02ce3e2903703c6439a056c75d1ce902961f38d268137037464e4065835606b468940159e2a3a840ee8f2e8013002413880150252000200ac09b00120294138830f01ea1dac0958583015a465a004c30f00120c5c03e8025088a) (q (ReplayFast.packedGroup 6 0xc43b780710fb203a202fc057000200cc5b188c500be2f52021c057002600960038db9000210e4b8188d31102586c6658057006648c4468899712f6009403e94db1c3e1aa401195130085009621c80010cea566470f8e5b18ae07bc1d685e51be621b472e4007800e332c91280071996082403080ab017a00040038ccb004a03ec20c8abf1a420a3c00040ab815637ca003c0bf015610e40038022817f02ac6f980c51c3e106405f80c31ad502fe469800100ae031470f88d1132e536c03e85e5017e48c4af2874f11024bac064922d085a3974b0895f7299e098c62b802b1a4103160558023085a106421c831d159d02ae00086050156315c69084390bc2234491694eb017d02ae00080570872031c03e80ab1c3e1b0c06240c7887200042f480c7051e332a063c64b04365c9462840c59996192c10d8c5680bf203c02f40bf80ae004a05ed24d1c3d02ce2fc800081530a3c190409983b6387c0e98d0b14d5015e0428c570832002c6908abf1c3e025c02b8e611ad6203c2398022812f17bc00040858c0a000202fc5e500f9015e1db866f08320e1c30589cf1c3e03ac02b8ccb1a9e017c6f84057876e021402b807c810b53ec1db8db9082a273c73040719cc210fc05f93d680af10fc9eb922d11a20e1a029c19f1c3e074c3f740438bf2397201fc9f11cc900f621b86471be9005e25c86b90d6e4a6400b80190b1100e63e284b3016500de1d78dd6806b00d42f7807d13e2387c415937d01321eb423d8022806b10642f7807d1a4227c406f8e1e804b53ec01940218be2000200fc5e50941006e33880008017534c00040078c96105c22e90e111a61e4444086c504b900169ba80712819000601280050026001c19c8000800b00d4072803d01a6001c00283a9086a178446a887b0dda002c2f480e7035a17f4b9f80bc800f008c0638023019a004c0028419003e039c003803d01a600d407281ad075a10d407892190042234446980530036245c100864b12861eacbb681e500161b5418d803905aa1d4c2fe83ef017a0ca433284ab0f3a17344b587bb0de5007e002803d01a600d40729219007a034c01a80e511a248b401b960f003d00de01e80d3006a039400283ad086a0334009812900a6250c08540218b7a03340098419007a034c01a80e5075a48644e788d3003e48c402e80e300f2549c01c401b804200f4069803501ca06b401180cd0026001420c83ad00a65eac3258007100216f421a80f1243207943d5976d012e234446986d5117e22043e4816b02ca006c3d987bb0f3a25ac3798753062200e200dc023007a034c01a80e5075a10d40788385070609cc191832913fe1e7401c896b019e1c5a003c03d01a600d40728005075a001c3dc8667003500d601b8013006a0f640214037806a0f54000403580ae001401e80d3006e004c18a8021075600d4516801f086a0c4401c8423007e115a02bc037002600042d38034806f00d401b882d00870334095803d01a600140118033064a0e94029906901d900fe01e80d311a248b472b85f501cd00d601e80d3000e17d407380350026536c4d088db004a00f40698005019a1aac0114035862e0c4400385f501ce199c01e80d30f720014a8b899b246200fc02995e5106600e407a8041003e2b5401a94bb017a0c5425580210756479a01fc667007a034c3dc9517133648c41888039007e15c4011805d01b100fea93951301b25644005403d8086008c01e801f004a001401f801300ae00cc02994cf111a48b446884f680af00fc009803d003e009400284370086008c30780e4807f010c000403d807a589c086803d00ae19ec01f82b90025015e0e586772ced00fe09580e50086008c01e803f000a0ecc33d810d01ce09241f2800b0bfa02f42c2932b0ad25ca201fc3170012021201ec057002600f4054803f01c902a601e80530086008c2ff8104810b00fc009403d80ae002401e801280af001c2258043062e040c002802300a6353c02b80e480870334009810d0086014c05480e5022221c400f4043819a004c18b8005065a0434089801f086e0444042804301ca031400386592bf2068c3d68768822703340098317000a044c21c8309000d044e0668013062e0014196810d00860c24091832d021a591c073870b01ca112c00280071066199c40d9517062a1eb401092b9076e4a14bcd40439336265c0214111819a004c18b8005065a043421b811300a602140889765000e039c32c87d7034617da089c0cd00260c5c00284370832575c00581c501ce273c0d083b70f5a0e5c0104111819a004c18b8005086e0abc0d1832d021a02143368230818b03340098317000a0cb408680e52c4e118c054801f01ce014c21b82af03465874042c88d245a010ea7c87e5085a00e201fc03f00a6021c05e80cd00465c942fe800a807f0334011804307660014042803e808702140108053019a008c0b681db021a43c48238043266a30ac0cb408580a60334011816d0256076c0868289076a0214062410d821a0f0c000410d80261fec01b410b8bd2002a084c5790b6e14da083c5f909410416b92800a80e7008c0b68072814747748f184c920e500d601a812315aa028c102410390e20002080c4e727d503fe2db85a081fb149c99b8c3281ef1e3c9ae40db81b61e2c244869481e7449c0799050802b572400a40f383ba) (ReplayFast.packedGroup 6 0x405286ad0c02288425240a58c0212e2040c05300ba009408780812eca1064916809191a2506a040c10f004a0c5c66280811c99022629b92810182032c28184b90222035203dc7fd0465014e08780250002014c2fc807a80a71064029407b804602bc347810e80a7014c4e74025823e002c63e83110016009403d80a5021e008ca1780b31a5101ee0008651001615e44e08d330002239c0b180f90622046c20c85bd021e002c21c806d00460ecc34784591a52234c08488af116e1d3c0dd8168804b002c18b8d1d023e002c03d8089065a31f4005831100020174b108067085e4d840528d2902c603242c586432e92263c4c8890f116216ac2d4879106ca094c16e8cf70c020092044c00b0622000463e865100ba58849b080a51a52052c32189c10ab63a2203dc41907860e8c2de810f03b6002c18880010bf21fec3f68d2900f6190c2ad808908b2029468988d100ba5bcc9168090823f046c0878425001600042fc86011a5203840b4411d819a44ea087c10f0001046e00588688233046406280d12111046684980d923f5045e8289181019a462a089d059230a03348c940e1876e0382087c60500a903fe18b83111b5e1d7403c40fd81fe4132013c8732762009a03ac07501fa45fc062918881fb035c067917a81eb45b48b580c722e1037697287fe80eb461c8be80c72329017e84c80cd2419015607a810f00260154621805f189a10e400080dd0cea283407d850900ea30b4b8188d111a603f44cb923117fe536c0f78c6b004617940a14075821e004c02f8c4d00aa310c50680fb0a1248945ff807501fb19ac21c88d111a6265c44092312a2e206c3d887010ee603f203ac05f2d92313202ac0dd2b320374225800118d6043c00980750c02010402a40fda47a5794b0d839280eb31ac06e844b0002180434c807501f9043e00580dd812e0004300800129ae31ac0208c0f0cda017c626858b0336310c08980dd021e58b4446888f2462212c2e385c90f5a068c8c987fb28aa544c01140dd81ea303c3368203000203ec86480dd0af2461c2a085490ef60b3a089cc8329764caca7686c72531017e00088310226303c04b8c6b0002017c5ff8095008217e4632858b0332066c011819f1885044e04b8c6b0002017c5ff85f9009231940cc802282231b8401840dd81ba303a07acc730222000404b80f50f5a27c408941158082464a089c5f91886303c6358a1f18c9044616c8c72821b01c4826410ba2da45bc0689046806f026401b8d4b075234fa01bd337006d041684380c52121040e900920b019a425a07fd195000e45f2076c0ed2092413c063904a81fb022c020918681eb20ac03d40f18b8a412a076c0ed22fe03348c440ed81a6001c8bd40eb8bca0002074c5f50909039e00684a481cb17e4300950a81c71e3cbb086da81c300cc43c40df876e250a06ec1150025001e26a80068107020c00340db8ade001a06cc4d3000d035e268800681a7133c00340d1899a001a067c4cb000d03362648006818f131c00340c5898a001a061c4ad000d02fe26b8006807b0cb401e40bd83e203fa055c6bf042d028e2ef815e813f0edc1d983ad1a79026629380fd182902563008000811f17e4349868d2909021e00485ef01de074a038c087000d017e047807100be52fc07d80f90012303c08a85ef00fa1ee40d787a91122223c426884b0c02173c003408fa97e03ec07c8012811715a4003407186d631ca02fc0ef1885015e327800080a70ecc011403f807e001a021c007012a4612020c4ab000d00fe051956f20de13348ed403d87865dca01ac3c303fa0da2019c08b000d00c627d80db000d00962418007800e02cc0188025199600ccafb8e5c8067021462b4031806a21fc9168001010a00cc61a804918120c5c01887db13e200f403e4031810a00040248030806700d46f9800110fe48b401f80330092348201fc0350002025c6f88049000220c40428df100fa109c1e8831f29e2359c68580528067395c35d8032806b000404b8085004a332c01a8c530bf2066462840358002025c441890f0bf239840688e5c806700fc70f4031862e302462c94eb16c500ae4188000804b0004003836b01de009441885ef1cca387c42d87b90006110c28c4007800e38f2012c0071c7a0c5c5ec80091a42396c000836b1cca52fc06482ee800f00c40008007006a00ca003cccb0056157c0008031004a192c00380130af203743ae95a701c25342003c02b0abe001c01280d70b7100ae0038025008200ac665961b2cfe21fa020c035002500f672b8e1e806b00c422880010ce6001c114840713e220ac3028825126e1fb404c80fa805700040478030800f001c73282d91a4100960128d21000e39946dc802b00021064a67922d13e2234470f80c3061a35aa019c033006a315a015c013062236e2012c025005636e2018c0071cc900ae66580071cca000420b94d3080e27c42fc807d1c3e397415282c90046315c1ea809f2c6600aa012c001051e36e2003c057002600c4a7780250062001c21c8cf52e365c0a018c0431a4204d402187ad000e015c21c8001174a2e1c33582030062332c32587e500820adc916899700fa387c1a78659103619c4087854f03461dc493188b525160cd2018c05700022e1c0038ba5007a2f4c02f8bb32ab22d8c20c8abf1c3e55cc00095592c42)))) (q (q (ReplayFast.packedGroup 6 0x74c3c7809307ee0fc41f980870166012405c80950116032c070805500360e643f580a30256010429081068037024c214804d0092025c042878f04d2008c04380e303a601f405980b9012a022cbe28055072a0bec14182fd03a2054402587f32d1655ac00d807321de02440198071173225345c84091a03e4154818902b203640cc814877f0e021cfc06180bb0485012e0268097010a02cc04a802b01165f140258090812701340158097010a11b4a78844503a5024604a80ec811b008c04c40498056025c0428049033e074a045c02300ff0c4c05b404d8056021402a80950166008c22183132a5a11b405b8427025d010601c97c501d900f60208071209500b601e802c80971e3c0e9839524721ffa01dc03b0096478c05f91e48097034c06891e8807b00f475681dd03c60344897403d805a00ec75681df2082033c81e4009812e0022016c0af009a4434068910e801302140598063001200f4a3d804b00fe0f8c3f8923900ae00b2040c0fb00a60872025c04b0166018cbe28009007a008c9b5808081070394297802c8103020402a404b8166018c004803d00460494088804a807b51ec05e8401085e00f2040c13503f65e24057407f87860da2037c6352442028c3ff404d815e04cc05f910a8013025c03f806f013a1fc403f806f013a0134031936b016651ec0428a1b03a61284a8580090ff600ac05680bd06d200dc085407f80c602cc02b84a1010a286a037c04d00c602cc0428a1b04f1013603180b3009a524425286b10baa018404b807f0a62036c037407f841601be04281d280c75f1403a405b81ae020400380bf226d016603f903a809f03f405f8090807741cc83880cf20e900b63c780db01a9008602b80d48037006c016803b009d007e05480cb01c251d402885b70a5a1484050812b0d62007c0ad80210b3d013e8c580d3233d00ee01d801b022d00ee27680850ffa013c02a402d8046006c84780970059003e06580e10942127c00786b10d5e0f6c283812a805b010403e401f80a2056c4c397448037006c07f9051000e467a00dc01f00b2024c074928b027603cc8eb824500b6006c144808300de0a44a3d803b2ca203ac88990bd097252ec64194ed0dee450c87291a906fa054c05d808a80374a2c8eb8f6d018a5f149a5914323520df403188a111464a9c43b808d0b7a006c2e880eb271214c4a3d9113217a47149ff802d0d961ab412c929106721b22046d34b23524a2c8eb97c52286018c45288591eda037c90780e7190616dc872911302620232079c0f30277016490280ff812e5df200fd1810946007c00692910d5a03ac24f40939ffe3f54372809281e71b94bbe92a1001a03ac252405980b203a6842809701fd016605f918100b203a42518f6d01be039c2db911103ba5f1489f40e980b202fc7b685db01d2037c8cb40e9a8ea03ca02cc0bf1eda03a406f80c501fe16f407585d90bb651ec8d4913f229a5ddc94580590da60a6c8e9837d00c6228445192a710ee09649c481b1067244440a88a1281ff02cc073d29901ce12e2062c021018a03fc94c80e78d5a039a074c0fb018a03a206fc0cb01c2148406f812b0ba204e694c84b900324b2a09ac03300e602be057902c820b008c9bb41038206041406c80d123f104ce06980cf2059037e06f80e10b5a04aa097c0b9007104b687c90f5018e43ca095c0a90c69005600a80fa81af40fc81d80d72081022e37588a104f50176045801280030174000408981120002072c0e50001021e0438000811f023c0004129a5020002093d4070001007e00f8000820f041c000404980920002077c0ef0001027604e800080cf019c00041258d6a0002091c36b000104862608000823f0b14000411b851a000208cc54500010446a6e800082135e8c00040ffabd6000207cd4bd00010386346800081bf193400040db8cea000206ac69b0001032e34980008193194400040c58bf60002056c9410a6d02a6000860100c1026676d8000806f00dc04c409f8f965cb203fc0c52079014e0298012804b04640124079981a4e6a036d121224a031c88f4027a4be009a004c001004600240544037813e00da02fc6990001017632793c680a7036c03c402580be480a011c0b3004a025c18b8e530046025c012800b1a59008e000807f00464d840a0814b00a6017421b810f0ca2025c0128311138201b4b81841511a2234c9168997246202b432c8cb72a8257e40d187710f5a1b1c71940ad815a0c9a011c023021e0f9404b80251cf101fe03f80c90832025c012810f0016000418a80cb1a5233ac30080e081970c5403f80c9012e009408784371afe037c73c407f804a01fa064c025062e025c72940c1a092035c82740afa05e033c815409b815e026c06c80d720e902be8ee9073000e47a204dd06f017e477a048c0d922fd020689e80d92271014e3288510804b16f40878311004a020402980ff2eca01b491684150121014e04d80010c0217e4188805301021dac0878025035616f400580af03b6449c3c78ea525c2013a057c10f03b6002c00080671346060489385eb022d026e00086010bf20c4402980810ed6043c01281ab0b7a076c0058147029a2c6c9b0809b224e465c8c0878f26ba035c15f919e8137020401285bd021e0c4407f809b2eca01b444688812b4e01e2040c0b3010102263008088814b) (q (ReplayFast.packedGroup 5 0x17c01380970166148431a800f0022167ca9c87870ffd003e00080a9004e038406585210c6a02cc0428097012a0014004801f00461294358859f003202c4005c03900a9002605480cb01c21e3c25284a10d62148405a4005800202a406580e100be009c04a809701660014225823b0012003c290806e801302a406580e1012a02cc96086e50a4218d42ea86b901561cea002c00101c2025404b808501660014005968a800b021400080e1012e002c00080cb00be025404b80850166129491c84a10ffe148444a8a0126ea00143d14001810a025c015800101b60024005ca1b0a9500260598085012e0254013802b0042000406d800900160074a3d801b24720da411e80b1007600dc16082fb0231008606d806128f601449f6883b094a542c3588021290614c2010c057278e046c1f8975501f202e2000c02b01b6002404a80b30001002604a80b30fee008496040018002011c06d844b047651ec09b80088003542c250811f02420002005c00b00570214011809700fa025400e80b328f600b43fb87e700561e3c0e9800926a604da015c0030056171402e9186805b008c04b807d003a025408a402ba24244940679122804f009c0428f8b012a02cca3d80970416074c1fb840506c63cbc78a8f49014e3d42013c20d07fe10141058097010a00ac0e88077004e0e62015c3ff080a0e6c013c7e71efd007604b80b30149006e04a809701660074073802b062e0104019801b012a009c02d402b803a025c04a977c804f0c5c0198109010a025c02a807d00ca025404b801d005602cc013802e803b0c5c02080330212006c042809700aa0254059802d00621fac081807d0096013403280ef003901360269137023a40fa026c05901a2036489a404b807e3ab4025804d03c60162025c1e1009500b60158317008200cc084801b010a025c02a8095016651ec01687eb09da01ec0888ead00fa01cc026806508822052026d0e901a2408a016c095016651ec0158317008200cc00d8085012e0154016805127da12943ff804d01de048c44a404d81724c1c2139698809717140ef902a80830254042807e8067006c0158085012e025405980330082036c22280d508da008c02b83f3016e01a458d954500930afc03a40418f1e03dc18f935280670214043801b0056025404b80b3013a012401180b90102015c06a80db03a653c421480e30112020c29c401b810a015404a80b300460134043808b009202e404983f307e20fdc189801b02320bec2c08073010a0254be280a90196038404b80330732207c29090f321ea033481240338196038404a80b30fd6028c02085210255006e04b804d010a) (ReplayFast.packedGroup 4 0x76008805f001e000404a80970166019c017804280370044070800300ae04ac00780a900be025c059801a801f025c04a80112efa017c0008085001e044a009c03d00250046042805500460254000809700225df43fb801d004a00440018001012a025c042806b26a601a405b96a50f1e112c15887370e6604a404f84de803f1b249cd401d8022007404a8085001d007601180950002025c008977d007e01340f087eb020603c403e4011812a0004008808500c60154013805a8023000404a8097020201d2001c001012a025c04280fb0006007c008802101960074080802781360784060904c8043000c04a809729da02a400f8011012a025c001925f010a03ec05980210416036c00b4021873a019471981a91a59007e04a97c50005007604a8097000649042748085016603240658c0d00460202008c09700220254bbe80028023000c0008095012e02cc008805b01c2032c0548f2f002d006e047815b2a720372008c003012e0402007c023057e02da004c1df00d9000e0468002800b02a406580e100be025c059806e8007021400080950006008c02480b68007008c04280fb012a014c08680128003009c00e8095012e021405980010046017c00f807d000a0024008800f0fd6000c341912a802303ec58d8038801f000405480cb01c2))) (q (ReplayFast.packedGroup 3 0x260598003012a025c94c800d09721ab425280010ffa0042002d299001a005c1078209041a005460680288007008c04b807d012a00043fd81148003025404b8085016600040018023001e007400880050a06002c0768079025a00240349353008a00d40398054801302cc0428095003a008c0078001001603b403c80088017025c04a801d010a02cc08097c52532303400540119ece3d5c06380071eba04047504005801e000c00880e100ae025404b80b30256001400d81390013003c0008095010a03d4096800900a9007600e80030022017c104800f0046000404a8097010a02cc00d852301f210bc017801f01d9) (q (ReplayFast.packedGroup 2 0x25c011801300f9001e00280010ff61ff404a809701660404073809d01fa049c0118052800b021402a809500021ff404280032f8a02cc04b81012532003425c86ad094a001c00c80cb01c202a40028139001204ac2918987181a008c03e87f50a961fec0054007a24a447c0039036801706ac69485a52365) (ReplayFast.packedGroup 1 0x280010ffa025404b80b3000e000c004950b020203f402780c08013025404b8a20800f001c00080950209001e04a8007021e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38609 : (runProg 6 (evenMask 217) (s38609,get4 s38609 0) p38609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [12] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h80 h87 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38609 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3147 93) 109),Z6658,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4094,Z7746,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z4920,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z5634 u56 56) u120 120),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z152,Z3452,Z6840,Z152⟩,⟨(R u87 Z969 87),Z4296,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1712,Z5073,Z1712,Z1712⟩,⟨(R (R Z2456 u44 44) u64 64),Z5856,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z293,Z3679,(R (R (R Z7201 u16 16) u64 64) u80 80),Z293⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z4575 u56 56) u120 120),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5221,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2586 49),Z6140,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z491,Z3857,(R (R Z7448 u16 16) u80 80),Z491⟩,⟨Z1382,Z4771,Z1382,Z1382⟩,⟨(R (R Z2079 u103 103) u120 120),Z5407,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u49 Z2902 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3254,(R (R Z6733 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z719 u80 80),Z4148,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),Z4954,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2317 109),Z5673,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z178,Z3500,(R (R Z6902 u16 16) u80 80),Z178⟩,⟨(R Z1015 u24 24),Z4430,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1760,Z5115,Z1760,Z1760⟩,⟨(R u49 Z2496 49),(R (R Z5970 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3733,(R (R Z7298 u16 16) u80 80),(R u87 Z332 87)⟩,⟨(R (R u88 Z1253 88) u120 120),Z4650,(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z1951,(R (R Z5273 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2626,Z6212,Z2626,Z2626⟩⟩,⟨⟨Z511,Z3886,(R (R Z7475 u16 16) u80 80),Z511⟩,⟨Z1412,Z4800,Z1412,Z1412⟩,⟨Z2136,Z5449,Z2136,Z2136⟩,⟨(R u124 Z2976 124),Z6417,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,Z6773,(R u65 Z62 65)⟩,⟨Z830,Z4203,Z830,Z830⟩,⟨(R u93 Z1580 93),Z4997,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z5719,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R (R Z7053 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1039,Z4475,Z1039,Z1039⟩,⟨(R Z1817 u103 103),Z5142,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2516 113),Z6016,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3769,(R Z7376 u64 64),(R u88 Z382 88)⟩,⟨Z1323,Z4691,Z1323,Z1323⟩,⟨(R u39 Z1981 39),Z5342,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u49 Z2687 49),Z6280,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z550,Z4008,Z7517,Z550⟩,⟨Z1442,Z4842,Z1442,Z1442⟩,⟨Z2204,Z5480,Z2204,Z2204⟩,⟨(R Z3022 u60 60),Z6510,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,Z6801,(R u1 Z100 1)⟩,⟨Z924,(R (R Z4238 u56 56) u120 120),Z924,Z924⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5028,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2385 45),(R (R Z5775 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z267,Z3633,Z7150,Z267⟩,⟨(R Z1121 u24 24),Z4515,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1849 108),(R (R Z5189 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2549 113),Z6080,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z455,Z3818,(R (R Z7417 u16 16) u80 80),Z455⟩,⟨Z1353,Z4740,Z1353,Z1353⟩,⟨(R u39 Z2031 39),Z5372,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2770,(R (R Z6317 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z573,Z4050,(R Z7696 u64 64),Z573⟩,⟨(R u29 Z1470 29),(R (R Z4872 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,(R (R Z5594 u56 56) u120 120),Z2235,Z2235⟩,⟨(R u124 Z3079 124),Z6578,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u62 Z3176 62),(R Z6672 u64 64),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4102,Z7771,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z4927,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2290 108),Z5642,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z160,Z3458,(R Z6847 u64 64),Z160⟩,⟨Z989,Z4319,Z989,Z989⟩,⟨Z1733,Z5082,Z1733,Z1733⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5890,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z297,Z3706,(R Z7256 u64 64),Z297⟩,⟨(R u87 Z1193 87),Z4595,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1924,Z5247,Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6154,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z497,Z3873,(R (R Z7455 u16 16) u80 80),Z497⟩,⟨Z1388,Z4775,Z1388,Z1388⟩,⟨Z2083,Z5431,Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z6360,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3263,Z6754,(R u65 Z34 65)⟩,⟨Z724,Z4155,Z724,Z724⟩,⟨(R u93 Z1528 93),Z4960,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z5679,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z184,Z3512,(R (R Z6933 u16 16) u80 80),Z184⟩,⟨(R u88 Z1020 88),Z4442,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1765,Z5121,Z1765,Z1765⟩,⟨(R u49 Z2502 49),Z5980,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3739,(R (R Z7305 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R u29 Z1267 29),Z4656,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1961,(R (R Z5294 u56 56) u120 120),Z1961,Z1961⟩,⟨(R Z2651 u56 56),Z6228,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z518,Z3975,(R (R Z7481 u16 16) u80 80),Z518⟩,⟨Z1416,Z4808,Z1416,Z1416⟩,⟨(R Z2158 u44 44),Z5457,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2992,Z6428,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3331,(R (R Z6783 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4215,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u87 Z1590 87) 93),Z5005,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u45 Z2338 45),Z5732,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3589,(R (R Z7073 u16 16) u80 80),Z247⟩,⟨(R u93 Z1076 93),Z4490,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5152,Z1822,Z1822⟩,⟨(R u113 Z2521 113),Z6032,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z392,Z3793,(R (R Z7401 u16 16) u80 80),Z392⟩,⟨Z1335,(R (R Z4696 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u39 Z1987 39),(R (R Z5348 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2708 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z4023,Z7558,Z556⟩,⟨Z1447,Z4849,Z1447,Z1447⟩,⟨(R Z2211 u44 44),Z5493,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3028 124),Z6524,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3394,Z6812,(R u65 Z115 65)⟩,⟨Z930,Z4251,Z930,Z930⟩,⟨(R u88 Z1647 88),Z5042,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2395 45),Z5797,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z277,Z3641,Z7179,Z277⟩,⟨(R u88 Z1134 88),Z4526,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1854,Z5201,Z1854,Z1854⟩,⟨(R u113 Z2553 113),Z6096,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z466,Z3841,(R (R (R Z7422 u16 16) u64 64) u80 80),Z466⟩,⟨Z1357,(R (R Z4747 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u39 Z2037 39),Z5377,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2783 u120 120),(R (R Z6328 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4062,Z7706,(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1475 29),Z4888,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5602,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3085 124),Z6592,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z6692,(R u65 Z21 65)⟩,⟨Z671,(R (R Z4107 u56 56) u120 120),Z7809,Z671⟩,⟨Z1500,Z4939,Z1500,Z1500⟩,⟨(R u45 Z2302 45),Z5654,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z165,Z3464,Z6854,Z165⟩,⟨Z997,Z4343,Z997,Z997⟩,⟨Z1749,Z5089,Z1749,Z1749⟩,⟨Z2469,Z5934,Z2469,Z2469⟩⟩,⟨⟨Z302,Z3712,Z7267,Z302⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4602,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z1936,Z5253,Z1936,Z1936⟩,⟨(R u113 Z2604 113),Z6172,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z503,Z3877,(R (R Z7459 u16 16) u80 80),Z503⟩,⟨Z1400,Z4786,Z1400,Z1400⟩,⟨(R u45 Z2096 45),Z5436,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2946,Z6384,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3309 124),Z6760,(R u1 Z38 1)⟩,⟨(R Z747 u16 16),Z4168,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),Z4979,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z5693,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z189,Z3531,(R (R Z6940 u16 16) u80 80),Z189⟩,⟨Z1025,Z4451,Z1025,Z1025⟩,⟨(R u39 Z1783 39),Z5129,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2508 113),Z5994,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z360,Z3759,Z7345,Z360⟩,⟨(R u93 Z1287 93),Z4670,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,(R (R Z5303 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u124 Z2662 124),(R (R Z6236 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z536,Z3982,(R (R Z7486 u16 16) u80 80),Z536⟩,⟨Z1424,Z4827,Z1424,Z1424⟩,⟨(R u108 Z2173 108),Z5463,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3012,Z6444,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R (R Z6788 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4226,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z5014,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u109 Z2359 109),Z5738,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z256,Z3614,(R (R Z7078 u16 16) u80 80),Z256⟩,⟨Z1095,Z4495,Z1095,Z1095⟩,⟨Z1830,Z5172,Z1830,Z1830⟩,⟨(R u49 Z2525 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z406,Z3799,(R (R Z7406 u16 16) u80 80),Z406⟩,⟨Z1342,(R (R Z4718 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u39 Z1996 39),Z5356,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u62 Z2742 62),(R (R Z6306 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z560,Z4031,(R Z7587 u64 64),Z560⟩,⟨(R u124 Z1452 124),Z4858,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2217 108),(R (R Z5499 u56 56) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3032 124),Z6540,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,Z6830,(R u65 Z125 65)⟩,⟨Z934,Z4270,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5050,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2409 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z284,Z3652,(R (R Z7191 u16 16) u80 80),Z284⟩,⟨Z1146,(R (R Z4539 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1860,Z5207,Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z475,Z3847,(R (R Z7438 u16 16) u80 80),Z475⟩,⟨Z1362,Z4755,Z1362,Z1362⟩,⟨Z2045,Z5384,Z2045,Z2045⟩,⟨Z2787,(R (R Z6336 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u108 Z595 108),Z4074,Z7718,(R u108 Z595 108)⟩,⟨(R u93 Z1484 93),(R (R Z4900 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2275 108),Z5611,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6606,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3234 u61 61) u64 64),(R Z6708 u64 64),(R u65 Z25 65)⟩,⟨Z696,Z4123,Z696,Z696⟩,⟨(R u62 (R u29 Z1504 29) 62),Z4943,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2313 109),Z5662,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z174,Z3489,(R Z6862 u64 64),Z174⟩,⟨Z1004,(R (R Z4354 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1755,Z5095,Z1755,Z1755⟩,⟨(R u108 Z2478 108),Z5958,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u39 Z318 39),Z3718,(R Z7292 u64 64),(R u39 Z318 39)⟩,⟨(R u88 Z1238 88),(R (R Z4607 u56 56) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1945,Z5262,Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z6184,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z507,Z3881,(R (R Z7465 u16 16) u80 80),Z507⟩,⟨Z1408,Z4792,Z1408,Z1408⟩,⟨(R u109 Z2116 109),Z5443,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2964 62),Z6406,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,Z6766,(R u1 Z42 1)⟩,⟨(R Z772 u80 80),(R (R Z4175 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z4987 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),(R (R Z5704 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z193,Z3566,(R (R (R Z6945 u16 16) u64 64) u80 80),Z193⟩,⟨Z1030,(R (R Z4455 u56 56) u120 120),Z1030,Z1030⟩,⟨(R Z1812 u103 103),(R (R Z5134 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2512 113),Z6006,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3763,Z7356,(R (R Z377 u16 16) u24 24)⟩,⟨Z1307,(R (R Z4677 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1974,(R (R Z5323 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u124 Z2674 124),Z6260,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z544,Z3998,Z7495,Z544⟩,⟨(R Z1435 u60 60),Z4837,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2182,(R (R Z5469 u56 56) u120 120),Z2182,Z2182⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3357,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z907,Z4232,Z907,Z907⟩,⟨(R (R Z1628 u24 24) u64 64),Z5020,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2381 u126 126),(R (R Z5749 u56 56) u120 120),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z262,Z3618,Z7099,Z262⟩,⟨(R Z1116 u24 24),(R (R Z4499 u56 56) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1840 u44 44),Z5178,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2529 49),Z6062,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R (R Z7412 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1347,Z4735,Z1347,Z1347⟩,⟨(R u39 Z2001 39),Z5362,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u62 Z2752 62),(R (R Z6312 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z564,(R (R Z4035 u56 56) u120 120),(R Z7622 u64 64),Z564⟩,⟨(R u124 Z1458 124),(R (R Z4864 u56 56) u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2223 108),Z5589,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3038,Z6560,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,Z6836,(R u65 Z129 65)⟩,⟨Z960,Z4278,Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),(R (R Z5839 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z288,Z3672,(R (R Z7196 u16 16) u80 80),Z288⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4563,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u108 Z1864 108),Z5215,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2576 49),Z6126,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z483,Z3852,(R (R (R Z7443 u16 16) u64 64) u80 80),Z483⟩,⟨Z1370,Z4761,Z1370,Z1370⟩,⟨Z2071,Z5398,Z2071,Z2071⟩,⟨(R u87 Z2828 87),(R (R Z6341 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u108 Z606 108),Z4083,Z7739,(R u108 Z606 108)⟩,⟨(R u93 Z1488 93),Z4910,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5619,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3096 124),Z6620,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3150 93) 109),Z6660,(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4095,(R Z7747 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z4922,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2286 108),Z5637,(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z157,Z3454,Z6842,Z157⟩,⟨(R u87 Z979 87),(R (R Z4297 u56 56) u120 120),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1723,Z5075,Z1723,Z1723⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5859 u56 56) u120 120),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z294,Z3680,Z7224,Z294⟩,⟨(R u87 Z1186 87),(R (R Z4576 u56 56) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1905 109),Z5238,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z6146,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z492,Z3861,(R (R Z7451 u16 16) u80 80),Z492⟩,⟨Z1383,Z4772,Z1383,Z1383⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5408 u56 56) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u49 Z2907 49),Z6350,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3259,Z6748,(R u65 Z30 65)⟩,⟨(R Z720 u80 80),Z4151,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z4955,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2318 109),Z5674,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z180,Z3503,Z6906,Z180⟩,⟨(R u88 Z1016 88),Z4431,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1761,Z5116,Z1761,Z1761⟩,⟨(R u49 Z2497 49),(R (R Z5972 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3735,(R (R Z7299 u16 16) u80 80),(R u87 Z334 87)⟩,⟨Z1254,Z4651,Z1254,Z1254⟩,⟨Z1954,Z5278,Z1954,Z1954⟩,⟨Z2628,Z6216,Z2628,Z2628⟩⟩,⟨⟨Z512,Z3947,(R (R Z7477 u16 16) u80 80),Z512⟩,⟨Z1413,Z4801,Z1413,Z1413⟩,⟨Z2146,(R (R Z5450 u56 56) u120 120),Z2146,Z2146⟩,⟨(R u124 Z2986 124),Z6420,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,(R (R Z6779 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4206,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u87 Z1581 87) 93),(R (R Z4998 u56 56) u120 120),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5720,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z226 65),Z3581,(R (R Z7068 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1042,Z4479,Z1042,Z1042⟩,⟨Z1818,Z5143,Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z6020,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3771,Z7383,(R u88 Z385 88)⟩,⟨Z1327,(R (R Z4693 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u39 Z1982 39),Z5343,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u49 Z2688 49),Z6288,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z551,Z4015,(R Z7521 u64 64),Z551⟩,⟨(R u124 Z1443 124),Z4844,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2205,Z5488,Z2205,Z2205⟩,⟨(R Z3023 u60 60),Z6512,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3376,(R Z6805 u64 64),(R u1 Z102 1)⟩,⟨Z926,(R (R Z4239 u56 56) u120 120),Z926,Z926⟩,⟨(R u88 Z1637 88),Z5037,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2386 45),(R (R Z5779 u56 56) u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z270,Z3635,(R Z7151 u64 64),Z270⟩,⟨(R u88 Z1122 88),Z4516,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1851,Z5196,Z1851,Z1851⟩,⟨(R u113 Z2550 113),Z6084,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z459,Z3821,(R (R Z7418 u16 16) u80 80),Z459⟩,⟨Z1354,Z4741,Z1354,Z1354⟩,⟨(R u39 Z2032 39),Z5373,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2779,(R (R Z6318 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z579,Z4051,Z7697,Z579⟩,⟨(R u29 Z1471 29),Z4875,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,Z5597,Z2241,Z2241⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6580,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6676,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4104,Z7774,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z4928,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),(R (R Z5643 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z161,Z3460,Z6848,Z161⟩,⟨Z991,Z4322,Z991,Z991⟩,⟨Z1735,Z5083,Z1735,Z1735⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5894 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z298,Z3707,Z7257,Z298⟩,⟨(R u87 Z1200 87),Z4596,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1925,Z5248,Z1925,Z1925⟩,⟨(R u49 Z2591 49),Z6156,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z498,Z3874,(R (R Z7456 u16 16) u80 80),Z498⟩,⟨Z1394,Z4777,Z1394,Z1394⟩,⟨(R u45 Z2084 45),Z5432,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z6366,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3296 124),Z6755,Z35⟩,⟨Z741,Z4162,Z741,Z741⟩,⟨(R u93 Z1529 93),Z4961,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z5687,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3521,(R (R Z6935 u16 16) u80 80),Z185⟩,⟨(R u88 Z1021 88),Z4443,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u39 Z1770 39),Z5122,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2505 49),Z5986,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z353,Z3741,(R (R (R Z7306 u16 16) u64 64) u80 80),Z353⟩,⟨Z1278,(R (R Z4658 u56 56) u120 120),Z1278,Z1278⟩,⟨Z1962,Z5298,Z1962,Z1962⟩,⟨(R Z2652 u60 60),(R Z6232 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z519,Z3976,(R (R (R Z7482 u16 16) u64 64) u80 80),Z519⟩,⟨Z1418,(R (R Z4809 u56 56) u120 120),Z1418,Z1418⟩,⟨(R Z2159 u44 44),Z5458,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2997 u126 126),Z6432,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3333,(R (R Z6784 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4216,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5006,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5733,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z249,Z3591,(R (R Z7074 u16 16) u80 80),Z249⟩,⟨(R u93 Z1077 93),Z4491,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,(R (R Z5153 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2522,Z6036,Z2522,Z2522⟩⟩,⟨⟨(R u88 Z395 88),Z3794,(R (R Z7402 u16 16) u80 80),(R u88 Z395 88)⟩,⟨Z1336,Z4706,Z1336,Z1336⟩,⟨(R u39 Z1989 39),Z5352,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2719 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z557,Z4026,(R Z7560 u64 64),Z557⟩,⟨(R u124 Z1448 124),Z4850,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2212 u44 44),Z5494,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3029 124),Z6528,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,Z6813,(R u65 Z116 65)⟩,⟨Z931,Z4253,Z931,Z931⟩,⟨(R u88 Z1650 88),(R (R Z5043 u56 56) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5798 u56 56) u120 120),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z281,Z3642,Z7180,Z281⟩,⟨(R u88 Z1137 88),Z4527,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1855 108),Z5202,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2554 113),(R Z6100 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z470,Z3842,(R (R Z7434 u16 16) u80 80),Z470⟩,⟨Z1358,Z4750,Z1358,Z1358⟩,⟨(R u39 Z2039 39),(R (R Z5378 u56 56) u120 120),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6329 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4063,Z7707,(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1477 29),(R (R Z4890 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2272 108),Z5603,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6596,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3228,Z6696,(R u65 Z22 65)⟩,⟨(R Z692 u16 16),(R (R Z4108 u56 56) u120 120),(R Z7811 u64 64),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z4940,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),Z5656,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z166,Z3465,(R Z6855 u64 64),Z166⟩,⟨Z998,Z4346,Z998,Z998⟩,⟨Z1750,Z5090,Z1750,Z1750⟩,⟨(R u108 Z2472 108),Z5942,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z305,Z3713,Z7278,Z305⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4603,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z1937,(R (R Z5254 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2605 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,Z3878,(R (R (R Z7460 u16 16) u64 64) u80 80),Z504⟩,⟨Z1403,Z4787,Z1403,Z1403⟩,⟨Z2107,Z5437,Z2107,Z2107⟩,⟨(R u62 Z2952 62),Z6386,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3314 u120 120) u126 126),Z6762,(R u1 Z39 1)⟩,⟨(R Z748 u16 16),Z4171,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z4980,Z1553,Z1553⟩,⟨(R u109 Z2326 109),(R (R Z5694 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z190,Z3534,(R (R Z6941 u16 16) u80 80),Z190⟩,⟨(R u88 Z1026 88),Z4452,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1789,Z5131,Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z5996,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z366,Z3760,(R Z7352 u64 64),Z366⟩,⟨(R u93 Z1292 93),Z4671,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,(R (R Z5309 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u124 Z2663 124),Z6244,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z539,Z3983,(R (R (R Z7487 u16 16) u64 64) u80 80),Z539⟩,⟨Z1425,Z4828,Z1425,Z1425⟩,⟨(R u108 Z2175 108),Z5466,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3015,(R Z6448 u64 64),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,(R (R Z6789 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z883,Z4227,Z883,Z883⟩,⟨(R u93 Z1595 93),Z5015,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2360 109),(R (R Z5739 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z258,Z3615,(R (R Z7080 u16 16) u80 80),Z258⟩,⟨Z1102,Z4496,Z1102,Z1102⟩,⟨Z1831,Z5173,Z1831,Z1831⟩,⟨(R u49 Z2526 49),Z6046,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3800,(R (R Z7408 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1343,(R (R Z4719 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u39 Z1998 39),Z5357,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u62 Z2743 62),(R (R Z6308 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z561,Z4032,Z7607,Z561⟩,⟨(R u124 Z1454 124),Z4859,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u108 Z2218 108),Z5502,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z3033 124),Z6548,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3420,Z6831,(R u65 Z126 65)⟩,⟨Z944,Z4274,Z944,Z944⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5053 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2411 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z285,Z3654,(R (R Z7192 u16 16) u80 80),Z285⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z4540 u56 56) u120 120),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u108 Z1861 108),Z5209,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2558 113),Z6114,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z476,Z3848,(R (R Z7439 u16 16) u80 80),Z476⟩,⟨Z1365,Z4756,Z1365,Z1365⟩,⟨Z2048,Z5385,Z2048,Z2048⟩,⟨(R u39 Z2801 39),(R (R Z6337 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z599,Z4075,(R Z7722 u64 64),Z599⟩,⟨(R u93 Z1485 93),Z4905,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z5613 u56 56) u120 120),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6608,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3235 u61 61) u64 64),Z6714,(R u65 Z26 65)⟩,⟨Z714,Z4126,Z714,Z714⟩,⟨(R u29 Z1505 29),Z4947,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z5663,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z175,Z3493,Z6869,Z175⟩,⟨Z1005,(R (R Z4356 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1756,Z5096,Z1756,Z1756⟩,⟨(R Z2485 u80 80),Z5960,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z328,Z3719,(R (R Z7294 u16 16) u80 80),Z328⟩,⟨(R u88 Z1239 88),(R (R Z4608 u56 56) u120 120),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1946,Z5263,Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z6192,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z508,Z3882,(R (R Z7466 u16 16) u80 80),Z508⟩,⟨Z1409,Z4793,Z1409,Z1409⟩,⟨(R u109 Z2121 109),Z5444,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2965 62),Z6408,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,Z6769,(R u1 Z43 1)⟩,⟨(R Z773 u80 80),(R (R Z4176 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z4991,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z5708,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3569,(R Z7015 u64 64),(R u1 Z195 1)⟩,⟨Z1031,(R (R Z4456 u56 56) u120 120),Z1031,Z1031⟩,⟨(R Z1813 u103 103),Z5137,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2513 113),Z6008,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3764,Z7362,(R (R Z378 u16 16) u24 24)⟩,⟨Z1317,(R (R Z4679 u56 56) u120 120),Z1317,Z1317⟩,⟨Z1975,Z5326,Z1975,Z1975⟩,⟨(R Z2677 u120 120),Z6264,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z545,Z3999,Z7496,Z545⟩,⟨(R Z1437 u60 60),Z4838,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2187,Z5474,Z2187,Z2187⟩,⟨Z3019,Z6501,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,Z6793,(R u1 Z91 1)⟩,⟨Z908,Z4235,Z908,Z908⟩,⟨(R (R Z1629 u16 16) u64 64),Z5022,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2382,(R (R Z5757 u56 56) u120 120),Z2382,Z2382⟩⟩,⟨⟨Z263,Z3619,Z7120,Z263⟩,⟨(R Z1117 u24 24),(R (R Z4500 u56 56) u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1845,(R (R Z5179 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2530 49),Z6064,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3814,(R (R Z7413 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1348,Z4736,Z1348,Z1348⟩,⟨(R u39 Z2002 39),Z5367,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2753,(R (R Z6313 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z565,(R (R Z4036 u56 56) u120 120),Z7688,Z565⟩,⟨(R u124 Z1459 124),Z4867,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u108 Z2224 108),Z5591,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3043,Z6564,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3434,Z6837,(R u65 Z130 65)⟩,⟨(R Z962 u23 23),Z4280,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2424 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z290,Z3674,(R (R Z7197 u16 16) u80 80),Z290⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4567,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1867,Z5216,Z1867,Z1867⟩,⟨(R u49 Z2577 49),Z6128,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z486,Z3854,(R (R Z7444 u16 16) u80 80),Z486⟩,⟨Z1376,(R (R Z4764 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2074,(R (R Z5399 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u87 Z2831 87),(R (R Z6342 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u108 Z607 108),Z4086,(R Z7740 u64 64),(R u108 Z607 108)⟩,⟨(R u93 Z1489 93),Z4912,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2281 108),(R (R Z5621 u56 56) u120 120),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6624,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u109 (R u93 Z3151 93) 109),Z6664,(R u1 Z6 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4098,Z7754,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1494 93),Z4924,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5638,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z158,Z3455,Z6843,Z158⟩,⟨(R u87 Z980 87),(R (R Z4298 u56 56) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1729,Z5079,Z1729,Z1729⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5865 u56 56) u120 120),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z295,Z3682,(R Z7226 u64 64),Z295⟩,⟨(R u87 Z1187 87),Z4587,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1906 109),Z5241,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6148,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z495,Z3866,(R (R (R Z7452 u16 16) u64 64) u80 80),Z495⟩,⟨Z1384,Z4773,Z1384,Z1384⟩,⟨(R (R Z2081 u103 103) u120 120),Z5411,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z2916 u61 61),Z6352,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3260,(R (R Z6749 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z721 u80 80),Z4152,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z4957,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2319 109),Z5675,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z181,Z3505,Z6911,Z181⟩,⟨Z1017,Z4434,Z1017,Z1017⟩,⟨Z1762,Z5117,Z1762,Z1762⟩,⟨(R u49 Z2499 49),Z5974,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3737,(R (R Z7301 u16 16) u80 80),(R u87 Z340 87)⟩,⟨(R u29 Z1255 29),Z4654,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1956,Z5279,Z1956,Z1956⟩,⟨(R (R Z2649 u56 56) u60 60),Z6220,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z513,(R (R Z3958 u56 56) u120 120),(R (R (R Z7478 u16 16) u64 64) u80 80),Z513⟩,⟨Z1414,Z4803,Z1414,Z1414⟩,⟨Z2156,Z5453,Z2156,Z2156⟩,⟨(R u124 Z2987 124),Z6425,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R (R Z6780 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4207,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5001,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2336 45),(R (R Z5721 u56 56) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3582,(R (R Z7069 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1065 u23 23),Z4486,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1819,(R (R Z5144 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3773,(R (R Z7398 u16 16) u80 80),(R u88 Z389 88)⟩,⟨Z1328,(R (R Z4694 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u39 Z1983 39),Z5345,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2693 49),(R Z6292 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z554,Z4016,Z7552,Z554⟩,⟨Z1445,(R (R Z4845 u56 56) u120 120),Z1445,Z1445⟩,⟨Z2209,Z5489,Z2209,Z2209⟩,⟨(R Z3024 u60 60),Z6516,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3378,Z6807,(R u1 Z103 1)⟩,⟨Z927,(R (R Z4240 u56 56) u120 120),Z927,Z927⟩,⟨(R u88 Z1641 88),(R (R Z5038 u56 56) u120 120),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z5785 u56 56) u120 120),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z275,Z3637,Z7158,Z275⟩,⟨(R u88 Z1132 88),Z4518,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z1852 108),Z5197,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2551 113),Z6088,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z460,Z3823,(R (R Z7419 u16 16) u80 80),Z460⟩,⟨Z1355,Z4742,Z1355,Z1355⟩,⟨(R u39 Z2034 39),Z5375,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6320 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4055,Z7699,(R Z586 u16 16)⟩,⟨(R u29 Z1473 29),Z4884,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2269 108),Z5598,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3083 124),Z6584,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6680,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4105 u56 56) u120 120),(R Z7775 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z4932,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2298 45),(R (R Z5649 u56 56) u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z162,Z3462,Z6850,Z162⟩,⟨Z992,Z4327,Z992,Z992⟩,⟨Z1736,(R (R Z5084 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u108 Z2466 108),Z5902,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z299,Z3708,Z7259,Z299⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4598,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1928,Z5249,Z1928,Z1928⟩,⟨(R u113 Z2602 113),Z6164,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z499,Z3875,(R (R Z7457 u16 16) u80 80),Z499⟩,⟨Z1395,(R (R Z4780 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u45 Z2089 45),Z5433,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2934 113),Z6368,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3297 124),Z6756,(R u1 Z36 1)⟩,⟨(R Z745 u16 16),Z4164,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z4962 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),(R (R Z5689 u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z187,Z3525,(R (R Z6937 u16 16) u80 80),Z187⟩,⟨(R u88 Z1022 88),Z4447,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1774,(R (R Z5123 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2506 113),Z5988,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z354,Z3756,Z7323,Z354⟩,⟨(R u93 Z1281 93),(R (R Z4659 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,(R (R Z5299 u56 56) u120 120),Z1963,Z1963⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6233 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z522,Z3978,(R (R Z7484 u16 16) u80 80),Z522⟩,⟨Z1419,Z4812,Z1419,Z1419⟩,⟨(R u108 Z2164 108),Z5459,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2999,Z6436,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3335,(R (R Z6785 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4218,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5008 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z251,Z3596,(R (R Z7076 u16 16) u80 80),Z251⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4492,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1825,Z5158,Z1825,Z1825⟩,⟨(R u49 Z2523 49),Z6040,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u88 Z398 88),Z3795,(R (R Z7403 u16 16) u80 80),(R u88 Z398 88)⟩,⟨Z1337,Z4707,Z1337,Z1337⟩,⟨(R u39 Z1990 39),Z5353,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2731,(R (R Z6298 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z558,Z4027,Z7582,Z558⟩,⟨(R u124 Z1449 124),Z4852,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2214 u44 44),(R (R Z5495 u56 56) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3030 124),(R Z6532 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3397,(R Z6817 u64 64),(R u65 Z117 65)⟩,⟨Z932,Z4254,Z932,Z932⟩,⟨(R Z1655 u80 80),Z5046,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5801,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z282,Z3644,Z7185,Z282⟩,⟨Z1138,(R (R Z4537 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u108 Z1858 108),Z5203,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2555 113),Z6108,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z471,Z3843,(R (R Z7435 u16 16) u80 80),Z471⟩,⟨Z1359,Z4751,Z1359,Z1359⟩,⟨Z2041,Z5381,Z2041,Z2041⟩,⟨(R Z2785 u126 126),(R (R Z6330 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4070,Z7710,(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1480 29),(R (R Z4894 u56 56) u120 120),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u108 Z2273 108),(R (R Z5604 u56 56) u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z6600 u64 64),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3229,(R Z6700 u64 64),(R u65 Z23 65)⟩,⟨(R Z694 u16 16),Z4118,(R Z7817 u64 64),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z4941,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),Z5658,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z167,Z3467,Z6857,Z167⟩,⟨Z999,Z4351,Z999,Z999⟩,⟨Z1751,Z5091,Z1751,Z1751⟩,⟨(R u108 Z2473 108),Z5946,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u39 Z309 39),Z3715,(R Z7282 u64 64),(R u39 Z309 39)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4604,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z1940,Z5257,Z1940,Z1940⟩,⟨(R u113 Z2612 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,Z3879,(R (R Z7462 u16 16) u80 80),Z505⟩,⟨Z1406,Z4789,Z1406,Z1406⟩,⟨(R u109 Z2110 109),(R (R Z5439 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2953 62),Z6388,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,(R Z6763 u64 64),(R u1 Z40 1)⟩,⟨Z750,Z4172,Z750,Z750⟩,⟨(R u29 Z1554 29),Z4981,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2328 109),Z5697,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z191,Z3559,(R (R Z6943 u16 16) u80 80),Z191⟩,⟨(R u88 Z1027 88),(R (R Z4453 u56 56) u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1799,Z5132,Z1799,Z1799⟩,⟨(R u113 Z2510 113),Z5998,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3761,Z7353,(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z4673,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,Z5315,Z1972,Z1972⟩,⟨(R u124 Z2668 124),Z6252,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z541,Z3984,(R (R (R Z7488 u16 16) u64 64) u80 80),Z541⟩,⟨Z1427,Z4831,Z1427,Z1427⟩,⟨(R u108 Z2176 108),Z5467,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3016,Z6496,Z3016,Z3016⟩⟩⟩,⟨⟨⟨Z88,Z3352,(R (R Z6790 u16 16) u80 80),Z88⟩,⟨Z894,Z4230,Z894,Z894⟩,⟨Z1606,Z5016,Z1606,Z1606⟩,⟨(R u109 Z2362 109),(R (R Z5743 u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z259,Z3616,(R (R (R Z7081 u16 16) u64 64) u80 80),Z259⟩,⟨Z1105,(R (R Z4497 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1834,(R (R Z5174 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2527 49),Z6052,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3810,(R (R Z7409 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1344,(R (R Z4720 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u39 Z1999 39),Z5358,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2744,(R (R Z6309 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z562,(R (R Z4033 u56 56) u120 120),(R Z7611 u64 64),Z562⟩,⟨(R u124 Z1455 124),Z4861,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2219 108),(R (R Z5505 u56 56) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3034 124),Z6552,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3422,Z6833,(R u65 Z127 65)⟩,⟨(R Z958 u23 23),Z4275,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5058,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z286,Z3656,(R (R Z7193 u16 16) u80 80),Z286⟩,⟨(R u88 (R u87 Z1177 87) 88),Z4556,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u108 Z1862 108),Z5212,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2574,Z6116,Z2574,Z2574⟩⟩,⟨⟨Z477,Z3849,(R (R Z7441 u16 16) u80 80),Z477⟩,⟨Z1368,Z4757,Z1368,Z1368⟩,⟨Z2067,(R (R Z5386 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u39 Z2804 39),(R (R Z6338 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u108 Z600 108),Z4079,Z7733,(R u108 Z600 108)⟩,⟨(R u93 Z1486 93),Z4906,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5616,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6612,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3242,(R (R Z6716 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z715,Z4138,Z715,Z715⟩,⟨(R u29 Z1506 29),(R (R Z4948 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),Z5666,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z176,Z3495,(R Z6873 u64 64),Z176⟩,⟨Z1009,Z4366,Z1009,Z1009⟩,⟨Z1757,(R (R Z5098 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u49 Z2490 49),Z5964,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3721,(R (R Z7296 u16 16) u80 80),(R u87 Z329 87)⟩,⟨(R u88 Z1241 88),Z4618,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1948,(R (R Z5264 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z6200,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z509,Z3883,(R (R (R Z7467 u16 16) u64 64) u80 80),Z509⟩,⟨Z1410,(R (R Z4795 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u109 Z2122 109),Z5445,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u60 60),Z6412,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,Z6770,(R u1 Z44 1)⟩,⟨(R Z774 u80 80),Z4187,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),Z4993,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z5713 u56 56) u120 120),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z3570,Z7022,(R u1 Z200 1)⟩,⟨(R u88 Z1032 88),Z4471,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1814 u103 103),Z5139,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2514 113),Z6012,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3765,Z7371,(R (R Z379 u16 16) u24 24)⟩,⟨Z1321,(R (R Z4680 u56 56) u120 120),Z1321,Z1321⟩,⟨Z1976,Z5340,Z1976,Z1976⟩,⟨Z2681,Z6272,Z2681,Z2681⟩⟩,⟨⟨Z546,Z4002,(R Z7500 u64 64),Z546⟩,⟨Z1440,Z4839,Z1440,Z1440⟩,⟨Z2189,Z5475,Z2189,Z2189⟩,⟨(R Z3020 u60 60),Z6502,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3363,Z6795,(R u1 Z92 1)⟩,⟨Z920,Z4236,Z920,Z920⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5023,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2383 45),(R (R Z5770 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z264,Z3620,(R Z7127 u64 64),Z264⟩,⟨(R Z1118 u24 24),Z4510,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1846 108),Z5182,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2531 49),Z6068,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R (R Z7414 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1350,Z4738,Z1350,Z1350⟩,⟨(R u39 Z2003 39),Z5368,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u62 Z2754 62),(R (R Z6314 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z567,Z4046,Z7689,Z567⟩,⟨Z1460,Z4869,Z1460,Z1460⟩,⟨(R u108 Z2225 108),Z5592,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3044,(R Z6568 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z141,Z3437,(R Z6838 u64 64),Z141⟩,⟨(R u87 Z967 87),Z4286,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5069 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2433 u103 103),(R (R Z5849 u56 56) u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z291,Z3675,(R (R Z7199 u16 16) u80 80),Z291⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z4573 u56 56) u120 120),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1871,Z5217,Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z6132,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z488,Z3855,(R (R Z7445 u16 16) u80 80),Z488⟩,⟨Z1380,Z4767,Z1380,Z1380⟩,⟨(R (R Z2077 u103 103) u120 120),Z5403,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6344 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u108 Z611 108),Z4087,Z7742,(R u108 Z611 108)⟩,⟨(R u93 Z1490 93),Z4916,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5624,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z6625 u64 64),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R u62 Z3175 62),Z6668,(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4099,Z7770,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1495 93),Z4926,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z5639 u56 56) u120 120),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z159,Z3456,Z6846,Z159⟩,⟨Z986,(R (R Z4300 u56 56) u120 120),Z986,Z986⟩,⟨Z1730,Z5081,Z1730,Z1730⟩,⟨(R (R Z2459 u16 16) u64 64),Z5886,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z296,Z3684,Z7240,Z296⟩,⟨(R u87 Z1190 87),Z4594,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1920 u103 103),(R (R Z5243 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),Z6152,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z496,Z3868,(R (R Z7453 u16 16) u80 80),Z496⟩,⟨Z1385,Z4774,Z1385,Z1385⟩,⟨(R Z2082 u120 120),(R (R Z5414 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2927 113),Z6358,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3261,Z6753,(R u65 Z32 65)⟩,⟨Z722,Z4154,Z722,Z722⟩,⟨(R u93 Z1527 93),Z4959,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),(R (R Z5676 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z182,Z3506,(R (R Z6932 u16 16) u80 80),Z182⟩,⟨Z1018,Z4435,Z1018,Z1018⟩,⟨Z1763,Z5120,Z1763,Z1763⟩,⟨(R u49 Z2500 49),Z5978,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3738,(R (R Z7302 u16 16) u80 80),(R u87 Z343 87)⟩,⟨(R u29 Z1261 29),Z4655,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1957,(R (R Z5281 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R Z2650 u56 56) u60 60),Z6224,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z517,Z3974,(R (R Z7480 u16 16) u80 80),Z517⟩,⟨Z1415,Z4806,Z1415,Z1415⟩,⟨(R Z2157 u44 44),Z5455,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2988 124),Z6426,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,(R (R Z6782 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4211,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),Z5003,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5724,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z244,Z3585,(R (R Z7071 u16 16) u80 80),Z244⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4487,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1821,Z5147,Z1821,Z1821⟩,⟨(R u113 Z2519 113),(R Z6028 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3774,(R (R Z7400 u16 16) u80 80),(R u88 Z391 88)⟩,⟨Z1330,(R (R Z4695 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u39 Z1984 39),Z5347,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2694 49),(R (R Z6293 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z555,Z4022,(R Z7556 u64 64),Z555⟩,⟨(R u124 Z1446 124),Z4848,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2210 u44 44),(R (R Z5490 u56 56) u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3026 124),Z6520,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,Z6809,(R u1 Z104 1)⟩,⟨Z929,Z4250,Z929,Z929⟩,⟨(R u88 Z1643 88),Z5041,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2394 45),Z5796,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z276,Z3639,(R (R Z7173 u16 16) u80 80),Z276⟩,⟨(R u88 Z1133 88),Z4519,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u108 Z1853 108),Z5199,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2552 113),Z6092,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z465,Z3830,(R (R Z7421 u16 16) u80 80),Z465⟩,⟨Z1356,Z4744,Z1356,Z1356⟩,⟨(R u39 Z2035 39),Z5376,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6326 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4058,(R Z7704 u64 64),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1474 29),(R (R Z4885 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2270 108),Z5599,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6588,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u62 (R Z3183 u61 61) 62),(R Z6688 u64 64),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4106 u56 56) u120 120),Z7803,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z4933 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2301 45),Z5653,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z164,Z3463,Z6851,Z164⟩,⟨Z993,Z4342,Z993,Z993⟩,⟨Z1737,Z5087,Z1737,Z1737⟩,⟨(R u108 Z2467 108),Z5930,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z300,Z3710,Z7266,Z300⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4599,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z1934,Z5252,Z1934,Z1934⟩,⟨(R u113 Z2603 113),(R Z6168 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z3876,(R (R Z7458 u16 16) u80 80),Z502⟩,⟨Z1396,Z4783,Z1396,Z1396⟩,⟨(R u45 Z2095 45),Z5434,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2942,Z6378,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3300,Z6758,(R u1 Z37 1)⟩,⟨(R Z746 u16 16),Z4167,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),Z4965,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z5692,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z188,Z3528,(R (R Z6938 u16 16) u80 80),Z188⟩,⟨Z1023,Z4450,Z1023,Z1023⟩,⟨(R u39 Z1782 39),Z5126,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2507 113),Z5992,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z357,Z3758,Z7344,Z357⟩,⟨(R u93 Z1286 93),(R (R Z4660 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5302,Z1967,Z1967⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6234 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z531,Z3979,(R (R (R Z7485 u16 16) u64 64) u80 80),Z531⟩,⟨Z1421,Z4826,Z1421,Z1421⟩,⟨(R u108 Z2166 108),(R (R Z5460 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3011,Z6440,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R (R Z6787 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4219,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u87 Z1593 87) 93),Z5011,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u109 Z2357 109),Z5737,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z255,Z3613,(R (R Z7077 u16 16) u80 80),Z255⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4494,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1828,(R (R Z5161 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2524 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3797,(R (R Z7405 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1341,(R (R Z4717 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u39 Z1993 39),Z5354,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2734,(R (R Z6300 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z559,Z4028,Z7583,Z559⟩,⟨Z1451,(R (R Z4855 u56 56) u120 120),Z1451,Z1451⟩,⟨Z2215,Z5498,Z2215,Z2215⟩,⟨(R u124 Z3031 124),Z6536,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3399,Z6829,(R u65 Z118 65)⟩,⟨Z933,Z4262,Z933,Z933⟩,⟨Z1659,(R (R Z5047 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u45 Z2398 45),Z5802,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z283,Z3649,(R (R Z7188 u16 16) u80 80),Z283⟩,⟨Z1140,(R (R Z4538 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u108 Z1859 108),(R (R Z5204 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2556 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z472,Z3845,(R (R Z7436 u16 16) u80 80),Z472⟩,⟨Z1360,Z4753,Z1360,Z1360⟩,⟨Z2043,Z5383,Z2043,Z2043⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6332 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z593,Z4071,(R Z7711 u64 64),Z593⟩,⟨(R (R u29 Z1483 29) u61 61),Z4897,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5607,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3089 124),Z6605,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3232 u61 61) u64 64),Z6704,(R u65 Z24 65)⟩,⟨(R Z695 u16 16),Z4119,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z4942,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5659 u56 56) u120 120),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z172,Z3488,Z6861,Z172⟩,⟨Z1003,(R (R Z4353 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1752,Z5093,Z1752,Z1752⟩,⟨Z2475,Z5956,Z2475,Z2475⟩⟩,⟨⟨(R u39 Z315 39),Z3716,Z7290,(R u39 Z315 39)⟩,⟨(R u88 (R u87 Z1235 87) 88),(R (R Z4606 u56 56) u120 120),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z1943,Z5259,Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z506,Z3880,(R (R Z7463 u16 16) u80 80),Z506⟩,⟨Z1407,Z4790,Z1407,Z1407⟩,⟨(R u109 Z2115 109),Z5442,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2956,Z6392,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3318,(R (R Z6764 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),(R (R Z4174 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),Z4985,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,(R (R Z5698 u56 56) u120 120),Z2329,Z2329⟩⟩,⟨⟨Z192,Z3564,(R (R Z6944 u16 16) u80 80),Z192⟩,⟨(R u88 Z1028 88),(R (R Z4454 u56 56) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1811,Z5133,Z1811,Z1811⟩,⟨(R u113 Z2511 113),Z6000,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3762,Z7354,(R Z375 u16 16)⟩,⟨Z1304,Z4676,Z1304,Z1304⟩,⟨Z1973,Z5318,Z1973,Z1973⟩,⟨(R u124 Z2669 124),Z6256,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z543,Z3991,Z7490,Z543⟩,⟨Z1430,(R (R Z4834 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u108 Z2177 108),Z5468,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3017,Z6498,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,(R (R Z6791 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z906,Z4231,Z906,Z906⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5017 u56 56) u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2364 109),Z5746,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z261,Z3617,Z7091,Z261⟩,⟨Z1114,(R (R Z4498 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1837,Z5177,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6060,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z434 65)⟩,⟨Z1345,Z4733,Z1345,Z1345⟩,⟨(R u39 Z2000 39),(R (R Z5359 u56 56) u120 120),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u62 Z2751 62),(R (R Z6310 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z563,(R (R Z4034 u56 56) u120 120),Z7618,Z563⟩,⟨(R u124 Z1457 124),Z4863,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u108 Z2220 108),Z5587,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3035 124),Z6556,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,Z6834,(R u65 Z128 65)⟩,⟨(R Z959 u23 23),Z4277,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5064,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2420 109),Z5838,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z287,Z3671,(R (R Z7194 u16 16) u80 80),Z287⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4562,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1863,Z5213,Z1863,Z1863⟩,⟨Z2575,Z6120,Z2575,Z2575⟩⟩,⟨⟨Z478,Z3850,(R (R Z7442 u16 16) u80 80),Z478⟩,⟨Z1369,Z4759,Z1369,Z1369⟩,⟨Z2069,Z5389,Z2069,Z2069⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z6340 u16 16) u80 80),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z605,Z4082,Z7735,Z605⟩,⟨(R u93 Z1487 93),Z4909,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2279 108),Z5618,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6616,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3245,Z6731,(R u65 Z28 65)⟩,⟨(R Z718 u80 80),Z4144,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z4953,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2316 109),(R (R Z5668 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z177,Z3498,(R (R Z6886 u16 16) u80 80),Z177⟩,⟨(R Z1010 u24 24),Z4427,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1759,Z5101,Z1759,Z1759⟩,⟨(R u49 Z2493 49),Z5968,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z331,Z3722,(R (R Z7297 u16 16) u80 80),Z331⟩,⟨(R u88 Z1244 88),Z4619,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1949,Z5271,Z1949,Z1949⟩,⟨(R u113 Z2617 113),Z6204,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z510,Z3885,(R (R Z7474 u16 16) u80 80),Z510⟩,⟨Z1411,Z4798,Z1411,Z1411⟩,⟨Z2133,Z5447,Z2133,Z2133⟩,⟨(R u124 Z2975 124),Z6416,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3323,Z6771,(R u1 Z45 1)⟩,⟨Z776,Z4195,Z776,Z776⟩,⟨(R u29 Z1569 29),Z4995,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2333 45),Z5718,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z218,Z3572,(R Z7052 u64 64),Z218⟩,⟨(R u88 Z1034 88),Z4472,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1815,Z5141,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6014,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z380,Z3767,Z7372,Z380⟩,⟨Z1322,Z4690,Z1322,Z1322⟩,⟨(R u39 Z1978 39),Z5341,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2682 49),Z6276,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z548,Z4007,Z7516,Z548⟩,⟨Z1441,Z4840,Z1441,Z1441⟩,⟨Z2203,(R (R Z5477 u56 56) u120 120),Z2203,Z2203⟩,⟨(R Z3021 u60 60),Z6504,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3372,Z6800,(R u1 Z99 1)⟩,⟨Z923,(R (R Z4237 u56 56) u120 120),Z923,Z923⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5025 u56 56) u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5774,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z265,Z3632,Z7137,Z265⟩,⟨(R Z1119 u24 24),Z4511,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,(R (R Z5183 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u49 Z2532 49),Z6072,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3817,(R (R Z7415 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1351,Z4739,Z1351,Z1351⟩,⟨Z2030,(R (R Z5369 u56 56) u120 120),Z2030,Z2030⟩,⟨(R Z2757 u56 56),(R (R Z6316 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z568,Z4047,Z7691,Z568⟩,⟨(R u29 Z1468 29),Z4871,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2231,Z5593,Z2231,Z2231⟩,⟨Z3051,Z6572,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z146,Z3451,Z6839,Z146⟩,⟨(R u87 Z968 87),Z4294,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5072,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,(R (R Z5853 u56 56) u120 120),Z2435,Z2435⟩⟩,⟨⟨Z292,Z3677,(R (R Z7200 u16 16) u80 80),Z292⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z4574 u56 56) u120 120),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5218 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2579 49),Z6136,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z489,Z3856,(R (R Z7447 u16 16) u80 80),Z489⟩,⟨Z1381,Z4768,Z1381,Z1381⟩,⟨(R Z2078 u103 103),(R (R Z5404 u56 56) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u49 Z2895 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z612 u80 80),Z4088,Z7743,(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z4917 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5632,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3100 124),Z6656,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38609 ok38609)
