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
private def s25927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 828752501791981604) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 8560181070686570725444) (lf 7852564517) (lf 7852564517))) (node (node (lf 22541666230281) (lf 774708756306296856) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964965) (lf 7822230227550390878248) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 7305577260705321746440) (lf 114912724082829) (lf 114912724082829)) (lf 1067481769849749676)) (node (node (lf 711647915559436422) (lf 900812289283219496) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857884217955877012) (lf 8265096213702441074752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 91268994875406) (lf 14295802005) (lf 14295802005)) (lf 1148555360443547838)) (node (node (lf 87421443301511) (lf 963882476215304259) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056383) (lf 1130538755796418572) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 91270471270436) (lf 6241820701) (lf 6241820701)) (lf 3457325))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855906) (lf 8265105198911463276568) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575395639430) (lf 1130511270958104632) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7047274567)) (node (node (lf 7379454313395251101828) (lf 10201096216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368207) (lf 7822338313941447966760) (lf 1368207) (lf 1368207)) (node (lf 5436399631) (lf 107761266884616) (lf 5436399631) (lf 5436399631)) (lf 2007157)) (node (node (lf 14026940559) (lf 864790088998453300) (lf 14026940559) (lf 14026940559)) (node (lf 105015642742935) (lf 117661971955796) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038151) (lf 82473304375316) (lf 14967038151) (lf 14967038151)) (lf 3547567)) (node (node (lf 31337759285257) (lf 1144031961552699459) (lf 31337759285257) (lf 31337759285257)) (node (lf 499741) (lf 10403086356) (lf 499741) (lf 499741)) (node (lf 778327) (lf 107764488110136) (lf 778327) (lf 778327)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 105563585773596) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 1130537660042870852) (lf 110514274869385) (lf 110514274869385)) (lf 15503777959)) (node (node (lf 81000834017446539126980612) (lf 954870333855924252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564660367504) (lf 117659287601196) (lf 105564660367504) (lf 105564660367504)) (node (lf 5436416017) (lf 7231952413996934955016) (lf 5436416017) (lf 5436416017)) (lf 69826975162423)) (node (node (lf 46732801155093) (lf 12215148598) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 747682759421771784) (lf 35737953542169) (lf 35737953542169)) (node (lf 1745097) (lf 7305793440084505690132) (lf 1745097) (lf 1745097)) (lf 3522833)) (node (node (lf 237595) (lf 6198817656675055681552) (lf 237595) (lf 237595)) (node (lf 17114341567) (lf 1130512368188047382) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 134153707094086) (lf 123709958095056) (lf 123709958095056)) (lf 3457353))) (node (node (node (lf 2617434119) (lf 918841536031588368) (lf 2617434119) (lf 2617434119)) (node (lf 12416524453) (lf 8265006123018195828766) (lf 12416524453) (lf 12416524453)) (node (lf 8560226109437932765320) (lf 1071984265065775208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960491)) (node (node (lf 7526974222789667537028) (lf 918821190502998046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337380) (lf 123157382692916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839151123) (lf 8707908112678497615880) (lf 5839151123) (lf 5839151123)) (lf 2023669)) (node (node (lf 6641530511650192507012) (lf 13087801408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526441) (lf 1130481581190922252) (lf 12953526441) (lf 12953526441)) (node (lf 1827019) (lf 134150485868566) (lf 1827019) (lf 1827019)) (lf 3440927)) (node (node (lf 990895282651873428) (lf 123154966773776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630403) (lf 13288824902) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 8707610890496253411364) (lf 1990891) (lf 1990891)) (lf 3408215)))) (node (node (node (node (lf 548883) (lf 3178857) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 7084369463003828371480) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 1071946881670430756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 8707908145663846449220) (lf 15638241477) (lf 15638241477))) (node (node (lf 79790579942186610048679940) (lf 819738699561877528) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532865973856010252) (lf 7527091329569755938856) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306155323589) (lf 9076464691784659927048) (lf 130306155323589) (lf 130306155323589)) (lf 1957999)) (node (node (lf 44531361898505) (lf 954855490918711336) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339772698647) (lf 117660629778496) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 127552879132686) (lf 1761367) (lf 1761367)) (lf 1040449)) (node (node (lf 100615985488007) (lf 13691805772) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056363) (lf 738675560569667598) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 114360215797796) (lf 15101305045) (lf 15101305045)) (lf 3522869))) (node (node (node (lf 7158066364012550996100) (lf 3228021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928731713944436742) (lf 86871887822876) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 40136939708425) (lf 1130517868027969592) (lf 40136939708425) (lf 40136939708425)) (lf 7986798663)) (node (node (lf 1006739467) (lf 1144021517937393688) (lf 1006739467) (lf 1006739467)) (node (lf 16040419471) (lf 116559507521576) (lf 16040419471) (lf 16040419471)) (node (lf 7449665551) (lf 129751499767816) (lf 7449665551) (lf 7449665551)) (lf 13724904574675183108148)) (node (node (lf 936828446616682632) (lf 954862087988478004) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 139652339056726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 90169885884436) (lf 135804116164759) (lf 135804116164759)) (lf 3293449)) (node (node (lf 1261038683667218440) (lf 15033172035) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12685058221) (lf 1130512368053829652) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 129754720993336) (lf 778271) (lf 778271)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 116558702215196) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012103) (lf 1130531063107223622) (lf 15638012103) (lf 15638012103)) (lf 1621353597059760168)) (node (node (lf 95118293049483) (lf 10469531676) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 8707691939896383438856) (lf 53331750363153) (lf 53331750363153)) (lf 17114783987)) (node (node (lf 117108257235091) (lf 900827140743299136) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719541) (lf 1130511267736879112) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843353) (lf 8707800032884510294036) (lf 1843353) (lf 1843353)) (lf 3162391)) (node (node (lf 1286299) (lf 7379454313390888255504) (lf 1286299) (lf 1286299)) (node (lf 1564831) (lf 1130534358420930582) (lf 1564831) (lf 1564831)) (node (lf 876611) (lf 130855843250256) (lf 876611) (lf 876611)) (lf 3457357))) (node (node (node (lf 10134560903) (lf 963849490866397200) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 112160789856286) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980235) (lf 1130534364192292972) (lf 13758980235) (lf 13758980235)) (lf 1941613)) (node (node (lf 7527046286980976582788) (lf 963857187447791646) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716973740197) (lf 8265006136212335362102) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 91268860657676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2007225)) (node (node (lf 7822230220957683957892) (lf 954873085252239432) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499755) (lf 16845471756) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 7674674279463350894614) (lf 2056403) (lf 2056403)) (lf 3195173)) (node (node (lf 34636696838159) (lf 85772107743256) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412161093) (lf 15570526312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 8707691956389057855526) (lf 1990819) (lf 1990819)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 105563317338136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912925767) (lf 1130512369261789222) (lf 6912925767) (lf 6912925767)) (node (lf 15906676901) (lf 8707908152260916215888) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869320014209028) (lf 900803493190197272) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15906218149) (lf 105564391079976) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898132676) (lf 7231799291609604079624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139654017663206)) (node (node (lf 1225023080250851340) (lf 878307491996762156) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855638) (lf 116561655005256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672326) (lf 135249460641806) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3187075)) (node (node (lf 7896026205551489900690) (lf 14227767363) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575917) (lf 1130511268139532302) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 135250937036836) (lf 14832803997) (lf 14832803997)) (lf 3178809))) (node (node (node (lf 2483101701) (lf 3162487) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 7822176177757792567324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 1130534360702631992) (lf 57729796874309) (lf 57729796874309)) (lf 16577798375)) (node (node (lf 7453250302387237781643) (lf 864780749122306076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581229) (lf 139649252048936) (lf 1581229) (lf 1581229)) (node (lf 12322920488879407054862) (lf 6125057697579801018376) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16443547829)) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1130480481410842632) (lf 1515577) (lf 1515577)) (node (lf 15101255881) (lf 108861583835156) (lf 15101255881) (lf 15101255881)) (lf 3260685)) (node (node (lf 10268893333) (lf 17046683715) (lf 10268893333) (lf 10268893333)) (node (lf 4362592311) (lf 1130534358286712852) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 114362363281476) (lf 15101321375) (lf 15101321375)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 702640711203520528) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 6715371534432717832222) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 1130538759688732742) (lf 128107132035269) (lf 128107132035269)) (lf 1621353596925313064)) (node (node (lf 112709673787525) (lf 810734798842003486) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308953267) (lf 105565196386356) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 8707745983091911983112) (lf 123159329734856) (lf 123159329734856)) (lf 17114783959)) (node (node (lf 86321931657349) (lf 954868685058244672) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719513) (lf 1130517864806744072) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 91269531746326) (lf 761883) (lf 761883)) (lf 3490073)) (node (node (lf 1286173) (lf 94567664025616) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 11141341222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 130857453863016) (lf 1925349) (lf 1925349)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (node (lf 15637749897) (lf 9371909846634584522782) (lf 15637749897) (lf 15637749897)) (node (lf 44535388872717) (lf 1130538762775740532) (lf 44535388872717) (lf 44535388872717)) (lf 7315693613)) (node (node (lf 9961376916589078724614) (lf 13087522846) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103916265447589) (lf 109963377180726) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879364) (lf 127552744914956) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056435)) (node (node (lf 30238247673875) (lf 13423108168) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564861) (lf 882790748511567884) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 7674728322658879438870) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326245)) (node (node (lf 10551960982613777399822) (lf 86871619387416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943860034904130) (lf 16846274670) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 7674728341350577111096) (lf 7315726437) (lf 7315726437)) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3260781) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 109961363914776) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789314) (lf 1130533259983028262) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 9003074085041038983332)) (node (node (lf 110511187435657) (lf 918841536568459288) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709974640019669132) (lf 7896107275837910876200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 9076473698983914684424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662515)) (node (node (lf 9731956877) (lf 11544059948) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 116561923440716) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 7674674275065304383502) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3318163)) (node (node (lf 1253401) (lf 1144030866671910996) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 1130531059349127182) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 127554489745446) (lf 6510338135) (lf 6510338135)) (lf 3391803))) (node (node (node (lf 4630618117) (lf 3342711) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 8264952078723155656732) (lf 15503646887) (lf 15503646887)) (node (lf 12101424440460528091144) (lf 1130517868833275972) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16040911047)) (node (node (lf 24740957921293) (lf 918823944650850332) (lf 24740957921293) (lf 24740957921293)) (node (lf 1581201) (lf 105564659515436) (lf 1581201) (lf 1581201)) (node (lf 5436448841) (lf 6789149491433807593480) (lf 5436448841) (lf 5436448841)) (lf 2023543)) (node (node (lf 7748434236364146507923) (lf 954863187500105782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 1130485978969063432) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761433) (lf 134150351650836) (lf 1761433) (lf 1761433)) (lf 3375377)) (node (node (lf 10268876937) (lf 6346364587667236257808) (lf 10268876937) (lf 10268876937)) (node (lf 8523341855) (lf 16845553686) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 114362497499206) (lf 1843297) (lf 1843297)) (lf 3211591))) (node (node (node (lf 1543577607) (lf 810737552788455440) (lf 1543577607) (lf 1543577607)) (node (lf 12416524455) (lf 98966650126366) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 1130534362313244752) (lf 15638077641) (lf 15638077641)) (lf 15638241449)) (node (node (lf 95118293049477) (lf 878307491057238046) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 112162266251316) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 8707754990291166740488) (lf 1728595) (lf 1728595)) (lf 140204310421687)) (node (node (lf 99516339626117) (lf 963877535526600768) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703129) (lf 1071941932593037320) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 114359276273686) (lf 1810635) (lf 1810635)) (lf 3473693)) (node (node (lf 103914386137229) (lf 109960827043856) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 13153894427) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 135255903092846) (lf 1925351) (lf 1925351)) (lf 3473749))) (node (node (node (lf 13356032135) (lf 734172511369134104) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 6715425583125804515368) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 78074452492296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130307900154029)) (node (node (lf 9731956871) (lf 774711497837576227) (lf 9731956871) (lf 9731956871)) (node (lf 6936804533563976614036) (lf 123157516910646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916693) (lf 8707908114877520871436) (lf 14295916693) (lf 14295916693)) (lf 2089087)) (node (node (lf 47832447049751) (lf 1144024269602144328) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 1130531059214909452) (lf 2056381) (lf 2056381)) (node (lf 794717) (lf 8560181045397803286550) (lf 794717) (lf 794717)) (lf 3260711)) (node (node (lf 999903581552459926) (lf 7527028270378879615000) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907840344261) (lf 16509747227) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 8560226100085774745656) (lf 7852630117) (lf 7852630117)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 7379508360984463310872) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 891802896575283236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 9076689904751377694788) (lf 6778560549) (lf 6778560549))) (node (node (lf 40133852274697) (lf 810737553325326360) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 8264952085320225423400) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 7674512142180183867400) (lf 130305886871749) (lf 130305886871749)) (lf 130307833036972)) (node (node (lf 1187857) (lf 918826688060915747) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 116561118134336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 101164599672846) (lf 16443416725) (lf 16443416725)) (lf 1148555359906676926)) (node (node (lf 100615985504407) (lf 963882483530252364) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466539) (lf 1130485979371716622) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 101166076067876) (lf 761933) (lf 761933)) (lf 3391797))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 117657945423896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 891813891691561016) (lf 1646665) (lf 1646665)) (lf 7047274535)) (node (node (lf 7379454317793297612932) (lf 13087473688) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1958055) (lf 8265060171711282511912) (lf 1958055) (lf 1958055)) (node (lf 7449747471) (lf 108860778528776) (lf 7449747471) (lf 7449747471)) (lf 7852679253)) (node (node (lf 9731940489) (lf 900818892459933748) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 123159530176596) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650887) (lf 7305586274501646270484) (lf 16577650887) (lf 16577650887)) (lf 3178761)) (node (node (lf 10330428896601853558792) (lf 1144031966183538774) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559221) (lf 16845537300) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 108863999754296) (lf 8523604055) (lf 8523604055)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 109961632350236) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399367) (lf 1130538759554515012) (lf 14027399367) (lf 14027399367)) (lf 9076870068535266164902)) (node (node (lf 86321394720907) (lf 963856087936163868) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 7305739390291907379208) (lf 6510223377) (lf 6510223377)) (lf 69826975031351)) (node (node (lf 46732801187861) (lf 12214362166) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638497305) (lf 1130494775062216712) (lf 31339638497305) (lf 31339638497305)) (node (lf 1745049) (lf 7674737328758622568468) (lf 1745049) (lf 1745049)) (lf 3227925)) (node (node (lf 253979) (lf 86871082516496) (lf 253979) (lf 253979)) (node (lf 1564855) (lf 1130517865746268182) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 135253218738246) (lf 843877) (lf 843877)) (lf 3375437))) (node (node (node (lf 4764917767) (lf 954852740864573456) (lf 4764917767) (lf 4764917767)) (node (lf 11342749833) (lf 105563719991326) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 1130534363923857512) (lf 1663051) (lf 1663051)) (lf 16040960235)) (node (node (lf 7527046280383705464964) (lf 954852741804097566) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 139650057355316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 78074720927756) (lf 14430150867) (lf 14430150867)) (lf 2023657)) (node (node (lf 7822122132367603810436) (lf 1144019866924638272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 1130484879725854732) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 135249997512726) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 990895282651873420) (lf 139647641436176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 16845946950) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 8560118002699601379364) (lf 1925315) (lf 1925315)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7379517368183718068248) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 828753601303609382) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 8560226107782356140102) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605864921497911300) (lf 864780748853870616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234469) (lf 100066832859176) (lf 11611234469) (lf 11611234469)) (node (lf 114912724033677) (lf 82472499068936) (lf 114912724033677) (lf 114912724033677)) (lf 1648386740300103782)) (node (node (lf 44531361882121) (lf 11275624488) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 123158187999296) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 129751902421006) (lf 65426781003847) (lf 65426781003847)) (lf 8523620417)) (node (node (lf 118209782210711) (lf 1144026463994478659) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 1130494775464869902) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 127554355527716) (lf 15101305037) (lf 15101305037)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 10847144912192706764834) (lf 6641584557038233780252) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874311) (lf 1044936279022436408) (lf 57729796874311) (lf 57729796874311)) (lf 7986798631)) (node (node (lf 9597722763) (lf 711654507528044572) (lf 9597722763) (lf 9597722763)) (node (lf 16040386703) (lf 117659019165736) (lf 16040386703) (lf 16040386703)) (node (lf 12322920488879407054918) (lf 130851011411976) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16443662549)) (node (node (lf 1204243) (lf 963869282075697204) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 139653010145376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 91269397528596) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 1261038683667202056) (lf 15033983072) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12685058205) (lf 1130517865612050452) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 134152767569976) (lf 8523603999) (lf 8523603999)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 734170311808974864) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 117658213859356) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512009) (lf 1130533262130511942) (lf 13490512009) (lf 13490512009)) (lf 13282128667113555558440)) (node (node (lf 112710479093899) (lf 13087506460) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 7305793433487435923464) (lf 123709085556937) (lf 123709085556937)) (lf 16577880279)) (node (node (lf 99516339626131) (lf 918839888039215168) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974313) (lf 891797947497889800) (lf 101717107974313) (lf 101717107974313)) (node (lf 1646745) (lf 8707908119275567382548) (lf 1646745) (lf 1646745)) (lf 3277079)) (node (node (lf 1302683) (lf 7822176171160722800656) (lf 1302683) (lf 1302683)) (node (lf 2089151) (lf 1130538756467507222) (lf 2089151) (lf 2089151)) (node (lf 942147) (lf 134154378182736) (lf 942147) (lf 942147)) (lf 3539277))) (node (node (node (lf 11208302727) (lf 963877532305375248) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 116558836432926) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053954476615417994) (lf 1130537662727225452) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7315742797)) (node (node (lf 1171471) (lf 1008893184392585246) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 105565330604086) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 101164465455116) (lf 1744981) (lf 1744981)) (lf 1908921)) (node (node (lf 7822230220957885309060) (lf 963880277192015939) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516147) (lf 738675560435449868) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 8707691947592964833302) (lf 1728667) (lf 1728667)) (lf 3227941)) (node (node (lf 10551816850382935736334) (lf 6641539518842936737816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 46734143692805) (lf 16846225512) (lf 46734143692805) (lf 46734143692805)) (node (lf 1597603) (lf 8707800042780114944038) (lf 1597603) (lf 1597603)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 7822320290746845429784) (lf 99517413531813) (lf 99517413531813)) (node (lf 5839052807) (lf 1130517866820010022) (lf 5839052807) (lf 5839052807)) (lf 16443547845)) (node (node (lf 84122371432583) (lf 900827138058944536) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218125) (lf 9371810772940340330536) (lf 15906218125) (lf 15906218125)) (node (lf 8117504253868195217548) (lf 7305586267904576503816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986913395)) (node (node (lf 1225023080250851336) (lf 954857689941966892) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104703966975552176150) (lf 117661166649416) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12617996332616565440534) (lf 6789140487533087719438) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3195139)) (node (node (lf 7896026202252887867526) (lf 14228676692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 1130512367651176462) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 101166210285606) (lf 14832738461) (lf 14832738461)) (lf 3211577))) (node (node (node (lf 4630585349) (lf 3211639) (lf 4630585349) (lf 4630585349)) (node (lf 12282306727) (lf 94568469331996) (lf 12282306727) (lf 12282306727)) (node (lf 44535120437257) (lf 1130537659237564472) (lf 44535120437257) (lf 44535120437257)) (lf 15638257863)) (node (node (lf 1155085) (lf 878307490923020316) (lf 1155085) (lf 1155085)) (node (lf 1417361) (lf 7084360466799689891884) (lf 1417361) (lf 1417361)) (node (lf 12322920488879407022094) (lf 6789140484234552836104) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16443416757)) (node (node (lf 14161191059) (lf 864791194952532022) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 698136016694919176) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843415) (lf 114359142055956) (lf 1843415) (lf 1843415)) (lf 3293453)) (node (node (lf 101715094462601) (lf 17047249022) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592287) (lf 1130537656821645332) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 127556503011396) (lf 17114587351) (lf 17114587351)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 734173610343907344) (lf 13221798021) (lf 13221798021)) (node (lf 11342766245) (lf 7895963155152276619294) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 1044949473161969744) (lf 15638012101) (lf 15638012101)) (lf 15638257865)) (node (node (lf 95118293082253) (lf 819744752982736926) (lf 95118293082253) (lf 95118293082253)) (node (lf 8929043885775664726162) (lf 9371810779537410097204) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912656949392) (lf 9076680864566774104072) (lf 114912656949392) (lf 114912656949392)) (lf 17114783927)) (node (node (lf 99516339658901) (lf 954868679756505152) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526455) (lf 1044920334828765192) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 101165136543766) (lf 680011) (lf 680011)) (lf 3375389)) (node (node (lf 10478164980977407000588) (lf 98965710602256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559225) (lf 16845684774) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 135255500439656) (lf 1990885) (lf 1990885)) (lf 3375445))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 123155906297886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162573) (lf 5460866824533992112136) (lf 59928820162573) (lf 59928820162573)) (lf 59930162339885)) (node (node (lf 87420906365067) (lf 1144003926154002462) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973625493) (lf 112162400469046) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 129751768203276) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2056427)) (node (node (lf 30238650343447) (lf 13422362691) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 1130511268005314572) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 8560172038198548529174) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 86441664369572064459407374) (lf 6641584554839210524696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 16375513115) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 8560172056890246201400) (lf 7852597349) (lf 7852597349)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 9371846792941266337816) (lf 125906229502117) (lf 125906229502117)) (node (lf 963880284776317062) (lf 1130534359494672422) (lf 963880284776317062) (lf 963880284776317062)) (lf 1892455)) (node (node (lf 110512261243017) (lf 954852741401444376) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400999) (lf 8265042157312772997160) (lf 1400999) (lf 1400999)) (node (lf 8707854109071898083468) (lf 90169080578056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880275)) (node (node (lf 114908697059469) (lf 13087637548) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 117661435084876) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 7674737325460087685134) (lf 14430134471) (lf 14430134471)) (lf 3350935)) (node (node (lf 13745439023113) (lf 14362632278) (lf 13745439023113) (lf 13745439023113)) (node (lf 499765) (lf 1130533258372415502) (lf 499765) (lf 499765)) (node (lf 794719) (lf 129753513033766) (lf 794719) (lf 794719)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 98966515908636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 1130531062973005892) (lf 114912455614661) (lf 114912455614661)) (lf 16040911015)) (node (node (lf 42333143965709) (lf 918820090991370268) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953428137) (lf 109962706092076) (lf 12953428137) (lf 12953428137)) (node (lf 6510223437) (lf 7305658325498614562824) (lf 6510223437) (lf 6510223437)) (lf 69826975260759)) (node (node (lf 1220629) (lf 954863182198366262) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 10402988040) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101239497) (lf 135249863294996) (lf 15101239497) (lf 15101239497)) (lf 3408145)) (node (node (lf 12416393365) (lf 7379382255796850196496) (lf 12416393365) (lf 12416393365)) (node (lf 12953575607) (lf 1130494776001740822) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 127556637229126) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293511))) (node (node (node (lf 2617319431) (lf 819744752043212816) (lf 2617319431) (lf 2617319431)) (node (lf 11342766217) (lf 7379517371482252951582) (lf 11342766217) (lf 11342766217)) (node (lf 14027399305) (lf 1130537660848177232) (lf 14027399305) (lf 14027399305)) (lf 15638012073)) (node (node (lf 112710479093893) (lf 900806791725080606) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 7896161325630509187124) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 9076689871766028861448) (lf 5839167571) (lf 5839167571)) (lf 140204310192311)) (node (node (lf 117108525670533) (lf 1008911876090257472) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 1130534357481406472) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 127553416003606) (lf 2056413) (lf 2056413)) (lf 3522845)) (node (node (lf 121506572181645) (lf 112159850332176) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 13154607172) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 135256305746036) (lf 1990887) (lf 1990887)) (lf 3490133))) (node (node (node (lf 1122313) (lf 702645109250031640) (lf 1122313) (lf 1122313)) (node (lf 1400971) (lf 7084360464600666636328) (lf 1400971) (lf 1400971)) (node (lf 100344827939109294114947084) (lf 5534689829625983565832) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307497500845)) (node (node (lf 10671497359) (lf 774711505823563816) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424759972) (lf 139650191573046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804037) (lf 81373390077966) (lf 14832804037) (lf 14832804037)) (lf 8523800687)) (node (node (lf 84023517546404981246148614) (lf 954875282128011340) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 1130533258238197772) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 8560226081394077073430) (lf 6510321693) (lf 6510321693)) (lf 3309863)) (node (node (lf 999903581552459918) (lf 92369177608216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377215173) (lf 16510050422) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 8707800052675719594040) (lf 7315693637) (lf 7315693637)) (lf 3473761))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 7896017195049270280216) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1130512369127571492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 8560226106682844512324) (lf 15906709733) (lf 15906709733))) (node (node (lf 40134926016521) (lf 810731500307120152) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068316684945203691532) (lf 7084369471799921393704) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 112713566560397) (lf 8559955857719852957704) (lf 112713566560397) (lf 112713566560397)) (lf 1067481769849749676)) (node (node (lf 9346855575561) (lf 918826693899681832) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 9371900858127027437632) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 108861181181966) (lf 134704470204565) (lf 134704470204565)) (lf 9408965512754617893054)) (node (node (lf 100615582834823) (lf 1008918473160097859) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466523) (lf 10403037198) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 107763145932836) (lf 6241755165) (lf 6241755165)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3178869) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 123155503644696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 1130512370469748792) (lf 44535120453701) (lf 44535120453701)) (lf 7986864231)) (node (node (lf 7379454317793767399558) (lf 1144003925751349272) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1958031) (lf 112161460944936) (lf 1958031) (lf 1958031)) (node (lf 7449698375) (lf 114358336749576) (lf 7449698375) (lf 7449698375)) (lf 64329148440629)) (node (node (lf 14026940557) (lf 900818886352986164) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 139652204838996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430036119) (lf 7674521155976508391444) (lf 14430036119) (lf 14430036119)) (lf 3211529)) (node (node (lf 1261021641035644936) (lf 15033172003) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559213) (lf 1130494775867523092) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 114361557975096) (lf 6376054815) (lf 6376054815)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 112160655638556) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 1130517868967493702) (lf 128107132035271) (lf 128107132035271)) (lf 1908841)) (node (node (lf 95117487743115) (lf 1008892084880957468) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691421747) (lf 139649520484396) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 7674674271766769500168) (lf 44535388905489) (lf 44535388905489)) (lf 13798732086116386390070)) (node (node (lf 83418980840614172431630340) (lf 13087719478) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953443865) (lf 828747552714588168) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843401) (lf 8560181044298291658772) (lf 1843401) (lf 1843401)) (lf 3277077)) (node (node (lf 221203) (lf 6641584550441164013584) (lf 221203) (lf 221203)) (node (lf 12819292319) (lf 1130531059885998102) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 127557308317776) (lf 942183) (lf 942183)) (lf 3391821))) (node (node (node (lf 4765048839) (lf 954842291477438480) (lf 4765048839) (lf 4765048839)) (node (lf 15637749925) (lf 7896107270340352737310) (lf 15637749925) (lf 15637749925)) (node (lf 630859) (lf 1130537662458789992) (lf 630859) (lf 630859)) (lf 16040943819)) (node (node (lf 7527046286980976582794) (lf 954849988058832926) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025196665124454420) (lf 7379562420672666271798) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 81373255860236) (lf 14295916691) (lf 14295916691)) (lf 2023609)) (node (node (lf 7822230220957885309074) (lf 918844288233209928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416524441) (lf 1130485979237498892) (lf 12416524441) (lf 12416524441)) (node (lf 1826971) (lf 7305658333195195957270) (lf 1826971) (lf 1826971)) (lf 3522847)) (node (node (lf 8117414155484147122316) (lf 6346382606463792283672) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 13959913552) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 8707908128071660404772) (lf 1925283) (lf 1925283)) (lf 3473751)))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 100065759117336) (lf 29140078370853) (lf 29140078370853)) (node (lf 5839069255) (lf 1130504672680280102) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 8707800060372300988486) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605869319544422404) (lf 878307490654584856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12684992677) (lf 7379562412976084877352) (lf 12684992677) (lf 12684992677)) (node (lf 130306960629957) (lf 6124994647185017716744) (lf 130306960629957) (lf 130306960629957)) (lf 17114718443)) (node (node (lf 1224988445433233416) (lf 13087604776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508503) (lf 139650862661696) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 130851414065166) (lf 65426781003799) (lf 65426781003799)) (lf 794689)) (node (node (lf 6715326495144419672198) (lf 1144026468625399884) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150015983770) (lf 828747553117241358) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 129753378816036) (lf 15101304989) (lf 15101304989)) (lf 3424567))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 10847144904496058220550) (lf 7084306414808068325404) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120453641) (lf 1130531062167699512) (lf 44535120453641) (lf 44535120453641)) (lf 6912794663)) (node (node (lf 13624254603) (lf 756694358065217564) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176328683662) (lf 123156577386536) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12322848423588385046542) (lf 134149546344456) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16443662517)) (node (node (lf 1543675923) (lf 1008905279020490804) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 137998775836694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101255893) (lf 101165002326036) (lf 15101255893) (lf 15101255893)) (lf 3178765)) (node (node (lf 84122774184073) (lf 1144037459110920259) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 1130531059751780372) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 135252279214136) (lf 15101321431) (lf 15101321431)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 878285499884830736) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 123155772080156) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 1130534361642156102) (lf 128106595147913) (lf 128106595147913)) (lf 13282128667113555558440)) (node (node (lf 86321394720901) (lf 1144000075715338268) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308936883) (lf 7822284277342989189172) (lf 16308936883) (lf 16308936883)) (node (lf 114912724066449) (lf 7674728314962298044424) (lf 114912724066449) (lf 114912724066449)) (lf 16577880247)) (node (node (lf 117108525670547) (lf 918839882200670272) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107974297) (lf 1130512367248523272) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008923978503880856) (lf 9076897043945958047764) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3408153)) (node (node (lf 1269907) (lf 7895963147455695224848) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 11007123492) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 135253889826896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 1008885487811190800) (lf 13355786375) (lf 13355786375)) (node (lf 12416524425) (lf 8265105202209998159902) (lf 12416524425) (lf 12416524425)) (node (lf 1679437) (lf 1130537662861443182) (lf 1679437) (lf 1679437)) (lf 7315742765)) (node (node (lf 1140973579) (lf 1008913529518686238) (lf 1140973579) (lf 1140973579)) (node (lf 99517816152213) (lf 7527172402059630149686) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 108861046964236) (lf 64327135158341) (lf 64327135158341)) (lf 135256306679992)) (node (node (lf 1237015) (lf 963880284506996808) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 1130494775330652172) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 9002839852772854530070) (lf 2056395) (lf 2056395)) (lf 3260709)) (node (node (lf 10551960965571011592206) (lf 7379409281792660979736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 55531042086981) (lf 15838961772) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 8707908129171172032550) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 7896107267041817853976) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 1044926383417786406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443547813)) (node (node (lf 110510650499207) (lf 918823944382414872) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460010125) (lf 7527172394363048755240) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 7674521149379438624776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13651122103080490516530)) (node (node (lf 1225023080250834952) (lf 1008900880973979692) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407757334) (lf 123158724870216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672278) (lf 8781388847497343172622) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3219847)) (node (node (lf 7896026205551489900678) (lf 1144030864524427348) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 532541) (lf 1130517865209397262) (lf 532541) (lf 532541)) (node (lf 1008927826794610844) (lf 108862791794726) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3277113))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 7084360458003596869660) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 1130538758749208632) (lf 57729259970569) (lf 57729259970569)) (lf 15638257831)) (node (node (lf 42332338626571) (lf 900805692213452828) (lf 42332338626571) (lf 42332338626571)) (node (lf 1581225) (lf 98967589650476) (lf 1581225) (lf 1581225)) (node (lf 12322920488879004368910) (lf 8560027915313891016712) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 134705544077493)) (node (node (lf 12013723795) (lf 878307492667850806) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 1130481580922486792) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101255833) (lf 127553281785876) (lf 15101255833) (lf 15101255833)) (lf 3211535)) (node (node (lf 10268893321) (lf 5756068777307456864272) (lf 10268893321) (lf 10268893321)) (node (lf 4228309023) (lf 1130538756333289492) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 129755526299716) (lf 14967038111) (lf 14967038111)) (lf 3342661))) (node (node (node (lf 1105927) (lf 711647910458277904) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 92369580261406) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490495625) (lf 1130531063778312272) (lf 13490495625) (lf 13490495625)) (lf 15638257833)) (node (node (lf 112710479126669) (lf 819741998096760862) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 7896107282434980642868) (lf 1482805) (lf 1482805)) (node (lf 123159329734800) (lf 7674737322161552801800) (lf 123159329734800) (lf 123159329734800)) (lf 16577781943)) (node (node (lf 117108525703317) (lf 954870336271843392) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639145) (lf 1130531058946473992) (lf 12416639145) (lf 12416639145)) (node (lf 12765570287955020955674) (lf 107762206408726) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3391773)) (node (node (lf 10478164998020038606868) (lf 100065222246416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115624304824) (lf 12349300792) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 134156257230956) (lf 1876163) (lf 1876163)) (lf 3391829))) (node (node (node (lf 11208417415) (lf 1144003925214478352) (lf 11208417415) (lf 11208417415)) (node (lf 1417387) (lf 139648580960286) (lf 1417387) (lf 1417387)) (node (lf 59928551661581) (lf 76974940848136) (lf 59928551661581) (lf 59928551661581)) (lf 7315497005)) (node (node (lf 9731956875) (lf 1144001175226966046) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025317) (lf 116560447045686) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 134149814779916) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 958573)) (node (node (lf 47830836387863) (lf 13423370312) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 1130512367516958732) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 8707745990788493377558) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 855771350710796430) (lf 6715371531134182948888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 16375832692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 7674737348549831868472) (lf 7047258181) (lf 7047258181)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 112160387203096) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035937878814244998) (lf 1130537658029604902) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449944167)) (node (node (lf 6198790635083801870468) (lf 963853888912908312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1958059) (lf 109962437656616) (lf 1958059) (lf 1958059)) (node (lf 5436432455) (lf 91268592222216) (lf 5436432455) (lf 5436432455)) (lf 16577880243)) (node (node (lf 9731956873) (lf 819754092724666420) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 123158993305676) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650899) (lf 9076734911060837531662) (lf 16577650899) (lf 16577650899)) (lf 3449251)) (node (node (lf 31337759301653) (lf 14362001475) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 1130534357884059662) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 130853024677926) (lf 8523620447) (lf 8523620447)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 100066027552796) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 1130533261996294212) (lf 13490512069) (lf 13490512069)) (lf 16577781959)) (node (node (lf 42334217707533) (lf 918841536836894748) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953428113) (lf 112161729380396) (lf 12953428113) (lf 12953428113)) (node (lf 5436448785) (lf 8560036922513145774088) (lf 5436448785) (lf 5436448785)) (lf 69826975260727)) (node (node (lf 29139004497941) (lf 963870381587324982) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772715033) (lf 16845438984) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843413) (lf 9002758786880050085908) (lf 1843413) (lf 1843413)) (lf 3440913)) (node (node (lf 12416393353) (lf 83572547584016) (lf 12416393353) (lf 12416393353)) (node (lf 1581247) (lf 1130504671606538262) (lf 1581247) (lf 1581247)) (node (lf 15101321425) (lf 129755660517446) (lf 15101321425) (lf 15101321425)) (lf 3375433))) (node (node (node (lf 4764803079) (lf 864770297789153296) (lf 4764803079) (lf 4764803079)) (node (lf 15637749927) (lf 8264961087021922041886) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035209) (lf 1130538760359821392) (lf 128107132035209) (lf 128107132035209)) (lf 1049465172316979368)) (node (node (lf 112711552966797) (lf 900827138461597726) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 116560312827956) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718215763) (lf 8560226073697495678984) (lf 7718215763) (lf 7718215763)) (lf 9372058511608756486326)) (node (node (lf 117110136348821) (lf 12886237248) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 1130537656016338952) (lf 12416622761) (lf 12416622761)) (node (lf 1810587) (lf 129752439291926) (lf 1810587) (lf 1810587)) (lf 3359007)) (node (node (lf 846763051944411276) (lf 116557896908816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 680003) (lf 16845930564) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 6789149506826970382372) (lf 1892547) (lf 1892547)) (lf 3539285))) (node (node (node (lf 13745036271621) (lf 711652308504789016) (lf 13745036271621) (lf 13745036271621)) (node (lf 1925291) (lf 7379508369780556333096) (lf 1925291) (lf 1925291)) (node (lf 100344827939107644646129676) (lf 81372987424776) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 130307833233612)) (node (node (lf 10671480971) (lf 810740302842593320) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 109964048269376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 82472901722126) (lf 14832803989) (lf 14832803989)) (lf 140204310388959)) (node (node (lf 87421443301523) (lf 954875276826345539) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564843) (lf 1130534357749841932) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 8707800033984021921814) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 8191210140077751713934) (lf 94568200896536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 16846340214) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 8707908139066776682552) (lf 7315693605) (lf 7315693605)) (lf 3514795))))) (node (node (node (node (node (lf 548875) (lf 3342691) (lf 548875) (lf 548875)) (node (lf 1400995) (lf 98966247473176) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 1044925283906158628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 9076734940747651481668) (lf 16443580645) (lf 16443580645))) (node (node (lf 40134926082057) (lf 819744752580083736) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532857727317475340) (lf 7379517376979811090472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301381) (lf 8781316786604770230280) (lf 121510062301381) (lf 121510062301381)) (lf 130307430383788)) (node (node (lf 44531361898509) (lf 918841537642201128) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638441930791) (lf 8265105220901695832128) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 114358739402766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040481)) (node (node (lf 100615985488019) (lf 13690830915) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 16845488142) (lf 2056371) (lf 2056371)) (node (lf 761885) (lf 108862657576996) (lf 761885) (lf 761885)) (lf 3506485))) (node (node (node (lf 1597587) (lf 3195253) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 139648178307096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 936849887965347896) (lf 57729259987013) (lf 57729259987013)) (lf 7449927719)) (node (node (lf 7379454317793767399556) (lf 1143997876692082712) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040419495) (lf 9371864816135868874792) (lf 16040419495) (lf 16040419495)) (node (lf 5033746447) (lf 127552476479496) (lf 5033746447) (lf 5033746447)) (lf 7852433461)) (node (node (lf 14026940553) (lf 918833290969448500) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 123159664394326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650839) (lf 9002686729286012026900) (lf 16577650839) (lf 16577650839)) (lf 3227913)) (node (node (lf 1261038683667218452) (lf 15033720928) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953559197) (lf 1130504671472320532) (lf 12953559197) (lf 12953559197)) (node (lf 1040479) (lf 127555697705016) (lf 1040479) (lf 1040479)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 7896161312436369653788) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 1044943975603830854) (lf 114912455614601) (lf 114912455614601)) (lf 1621353597059760200)) (node (node (lf 112709673787531) (lf 10940022812) (lf 112709673787531) (lf 112709673787531)) (node (lf 7717953587) (lf 7084369478396991160372) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 8560117987306438590472) (lf 53331750395921) (lf 53331750395921)) (lf 13798700558169410289718)) (node (node (lf 86321931657363) (lf 1144014369366499382) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511025036863824265240) (lf 1130504670667014152) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101141145) (lf 8560226080294565445652) (lf 15101141145) (lf 15101141145)) (lf 3326229)) (node (node (lf 221195) (lf 6715371526736136437776) (lf 221195) (lf 221195)) (node (lf 17114325175) (lf 1130533258909286422) (lf 17114325175) (lf 17114325175)) (node (lf 942187) (lf 129756331606096) (lf 942187) (lf 942187)) (lf 3440973))) (node (node (node (lf 9597689991) (lf 963859940119330832) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 109961766567966) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 1130538761970434152) (lf 15772262603) (lf 15772262603)) (lf 9224444023324234301610)) (node (node (lf 7527046286980775231620) (lf 963859941058854942) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 7822284278442500816950) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 90169349013516) (lf 16309215443) (lf 16309215443)) (lf 2007273)) (node (node (lf 7822230218758660702340) (lf 954873083104755784) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7084382990303170461848) (lf 10403020812) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1728715) (lf 7305739397988488773654) (lf 1728715) (lf 1728715)) (lf 3178789)) (node (node (lf 1302559) (lf 7084252369413516525592) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 16846028880) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 8560118003799113007142) (lf 1990851) (lf 1990851)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 7822284261949826400280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47833655336967) (lf 1130511269750145062) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906676933) (lf 9076734941847163109446) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869320014209030) (lf 900809545872900120) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11611185293) (lf 8265006128515753967656) (lf 11611185293) (lf 11611185293)) (node (lf 121509793800333) (lf 6789077433839769534472) (lf 121509793800333) (lf 121509793800333)) (lf 17114718439)) (node (node (lf 10035389073414974177288) (lf 864785690951942188) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633159703) (lf 112163608428616) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 134149948997646) (lf 65426780905495) (lf 65426780905495)) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 1008922871206674499) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 1130504671069667342) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 134151425392676) (lf 14832804045) (lf 14832804045)) (lf 3506487))) (node (node (node (lf 1409359877) (lf 3342709) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 7527028272577902870556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 1130533261190987832) (lf 57729259986953) (lf 57729259986953)) (lf 16040927463)) (node (node (lf 13624270987) (lf 810737553593761820) (lf 13624270987) (lf 13624270987)) (node (lf 1417385) (lf 9371954888128416448552) (lf 1417385) (lf 1417385)) (node (lf 12322920481182422974478) (lf 135249057988616) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 16443547861)) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 137999849668635) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430150857) (lf 107762072190996) (lf 14430150857) (lf 14430150857)) (lf 3244301)) (node (node (lf 101715094462613) (lf 17046986878) (lf 101715094462613) (lf 101715094462613)) (node (lf 864795044384964764) (lf 1130533258775068692) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114603743) (lf 108864805060676) (lf 17114603743) (lf 17114603743)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 734172510832263184) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 139648446742556) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399365) (lf 1130537660177088582) (lf 14027399365) (lf 14027399365)) (lf 1621353597059530792)) (node (node (lf 95117487743109) (lf 774706001822973982) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 8265006135112823734324) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 8560172030501967134728) (lf 123709085556881) (lf 123709085556881)) (lf 17114783975)) (node (node (lf 117110136283283) (lf 918841539252813888) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 936833943771676680) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 90170020102166) (lf 778333) (lf 778333)) (lf 3424537)) (node (node (lf 1269899) (lf 92368640737296) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 16845668388) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 129757942218856) (lf 1892581) (lf 1892581)) (lf 3408207))) (node (node (node (lf 10134610055) (lf 10939924496) (lf 10134610055) (lf 10134610055)) (node (lf 15637881001) (lf 117658348077086) (lf 15637881001) (lf 15637881001)) (node (lf 59928820162629) (lf 1130538762373087342) (lf 59928820162629) (lf 59928820162629)) (lf 59930564993069)) (node (node (lf 2080514063) (lf 10603749406) (lf 2080514063) (lf 2080514063)) (node (lf 134702322573461) (lf 7896107283534492270646) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 114358605185036) (lf 64327135043605) (lf 64327135043605)) (lf 2089211)) (node (node (lf 17044108140563) (lf 13422362659) (lf 17044108140563) (lf 17044108140563)) (node (lf 11584834534455200006170) (lf 1130504670935449612) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1663131) (lf 7305793441184017317910) (lf 1663131) (lf 1663131)) (lf 3309861)) (node (node (lf 10551960982613777399830) (lf 8264852997332330070040) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412128261) (lf 16846258284) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 7305793459875714990136) (lf 1876069) (lf 1876069)) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 8265042148516679974936) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044231) (lf 1130531060959739942) (lf 127008023044231) (lf 127008023044231)) (lf 15369543845)) (node (node (lf 110510650499205) (lf 918817891968114712) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739076749) (lf 7822320299542938452008) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 8559964864919107715080) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662547)) (node (node (lf 79724190736521) (lf 11543085091) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 139651399532616) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248573974) (lf 7674593210272011567118) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293443)) (node (node (lf 7896026205551422750854) (lf 1144030862041055299) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 1044920335231418382) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 114360350015526) (lf 1826911) (lf 1826911)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3277175) (lf 2483134469) (lf 2483134469)) (node (lf 12282290311) (lf 7896017197248293535772) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 1130512371275055172) (lf 57729796874249) (lf 57729796874249)) (lf 16577847527)) (node (node (lf 24740152582149) (lf 900827138327379996) (lf 24740152582149) (lf 24740152582149)) (node (lf 1384593) (lf 100067101294636) (lf 1384593) (lf 1384593)) (node (lf 1712209) (lf 8707601867903835865096) (lf 1712209) (lf 1712209)) (lf 1103514964915290292)) (node (node (lf 14161207443) (lf 900819985864613942) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 1130484879457419272) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761481) (lf 129752305074196) (lf 1761481) (lf 1761481)) (lf 3244303)) (node (node (lf 101715094446217) (lf 6198790635077291409424) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341879) (lf 10403102742) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 135253084520516) (lf 17114587295) (lf 17114587295)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 878288798419763216) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 94568603549726) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1130533262801600592) (lf 128106595131529) (lf 128106595131529)) (lf 15638241481)) (node (node (lf 112711552868493) (lf 864777994370547742) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329702032) (lf 8560181037701221892104) (lf 123159329702032) (lf 123159329702032)) (lf 16577650871)) (node (node (lf 99516071190661) (lf 963875884313002048) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639129) (lf 1130533257969762312) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 108861718052886) (lf 1827037) (lf 1827037)) (lf 3440925)) (node (node (lf 10478164998020038606860) (lf 105562780467216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 565315) (lf 16845832248) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 135255768875116) (lf 1876131) (lf 1876131)) (lf 3424597))) (node (node (node (lf 13355901063) (lf 1143993478645571600) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 7527046293573482151976) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 5460875831733246869512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429720636300764741676)) (node (node (lf 87420906365063) (lf 1144021518340046878) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322458773) (lf 117659958689846) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 135249326424076) (lf 14295916741) (lf 14295916741)) (lf 1711431637323710524)) (node (node (lf 47832447000599) (lf 1144024264971190339) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 1130517865075179532) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 7674737329858134196246) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 999886538786652302) (lf 7084306412609045069848) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747322053) (lf 16846323828) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 8560181064089500958776) (lf 7047258149) (lf 7047258149)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 116558433779736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 1130538757541249062) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986815079)) (node (node (lf 7379382255801213173892) (lf 10939990040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1564839) (lf 9371846801737359360040) (lf 1564839) (lf 1564839)) (node (lf 7449747527) (lf 101164197019656) (lf 7449747527) (lf 7449747527)) (lf 9224480056519836713138)) (node (node (lf 114908697059465) (lf 864790095440904244) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 139651667968076) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134423) (lf 8707908115977032499214) (lf 14430134423) (lf 14430134423)) (lf 3482023)) (node (node (lf 31337759301641) (lf 14362894422) (lf 31337759301641) (lf 31337759301641)) (node (lf 499757) (lf 1130485979774369812) (lf 499757) (lf 499757)) (node (lf 6510338079) (lf 135251071254566) (lf 6510338079) (lf 6510338079)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 7822284264148849655836) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 1130534361507938372) (lf 128106595147973) (lf 128106595147973)) (lf 16577781927)) (node (node (lf 42334217805837) (lf 954852741669879836) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953395345) (lf 116559775957036) (lf 12953395345) (lf 12953395345)) (node (lf 6510223433) (lf 8707610875103090622472) (lf 6510223433) (lf 6510223433)) (lf 65428660084791)) (node (node (lf 46731190542357) (lf 1008906378532118582) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542185) (lf 738675560167014408) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101239449) (lf 7674674278363839266836) (lf 15101239449) (lf 15101239449)) (lf 3457297)) (node (node (lf 828746454143238280) (lf 85771570872336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 1130511268676403222) (lf 12953575583) (lf 12953575583)) (node (lf 15101305041) (lf 130855172161606) (lf 15101305041) (lf 15101305041)) (lf 3424585))) (node (node (node (lf 2617368583) (lf 878307490117713936) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 100066161770526) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012041) (lf 1130533264412213352) (lf 15638012041) (lf 15638012041)) (lf 7449976939)) (node (node (lf 6346382602072256233604) (lf 918823944785068062) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93089501971846011145191444) (lf 117659824472116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7718232147) (lf 9076734907762302648328) (lf 7718232147) (lf 7718232147)) (lf 16577896681)) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622745) (lf 1130538755527983112) (lf 12416622745) (lf 12416622745)) (node (lf 1827027) (lf 130851950936086) (lf 1827027) (lf 1827027)) (lf 3408159)) (node (node (lf 990878240020267148) (lf 117657408552976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 13288128539) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 8560036937906308562980) (lf 1892515) (lf 1892515)) (lf 3359063))) (node (node (node (lf 40134925950981) (lf 756694357796782104) (lf 40134925950981) (lf 40134925950981)) (node (lf 1417261) (lf 7527082322370501181480) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 7231790284410349322248) (lf 114912724082885) (lf 114912724082885)) (lf 130307833233580)) (node (node (lf 10671480967) (lf 900812295390167080) (lf 10671480967) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 112163071557696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 90169483231246) (lf 16443416773) (lf 16443416773)) (lf 1148555360443678910)) (node (node (lf 100615582834835) (lf 954875284275494988) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564827) (lf 1130537656284774412) (lf 1564827) (lf 1564827)) (node (lf 761941) (lf 8707908120375079010326) (lf 761941) (lf 761941)) (lf 3391789)) (node (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 125907840311429) (lf 747687708499165220) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 7674737355146901635140) (lf 7852564549) (lf 7852564549)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p25927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c31588389e9b18bc32e4f4b84e2197241fc1a105b63d1a40ac83f10293d262ff84ef0d513d1e122830b0f22198a7a2c1b91e87010c0514f178c123c5a7a0c5af0b813c5e2808f168f2f21243cb836e9e7f18140484f3d89de2a0279dc3091e313ce60dc8043013d3cde10287e69073198c34986c710721df279ac1ad0145101e1ef84069e6716440ef4749907a1d22798c309045d198e10086629e5f197c33b4f2d825a05ea77bc63307c2112477b4f2b891e12142b84f298d9217b2793c43f0cb920e63cd8838900720fc40185cc9e4b081411d47198e321eca418c83d10613c8e37d868a9dab080402d86638c563b52048c6630d01023e047800101213c8618d823a9e3f0f5c01983f49e2f0f7c78b4f1d8eaa1d7a763c27d07191eb676387ac9e370804315830f045d3c5e0288f169e330804316822e9e2f114c2034f15837a09b40524f13879a16dc0fc481390261df241ac30905b61e4441a4f11801a007430984ff080d3c3e28081629e133c243234f0d8ac21242785c5f10c993c263f988109e0f3ad4404475d80f21d72782c61309fe3af2715c3df1c55000e02c817b00060232781c30f1069204e3cd88130c913c06314850f08293bfe772805d1dfb204477dc08d0e531fcc3944ef9836a01a4051432d8c7a01b420f432b86560dec1964ef18082045c76c4eab83fe3aaa41ac2011de11dde100830b048e08bc761864e8e6f03c43bb88350e6d3bde292841e9deb00340c74ef3840209141168ec901193bc63118061045d10661f084189ddf0804096819d061208bc0bd87790e97207c3a5430380e6107217fc30306e60bfa3f3c0790fcd3bb62918418955f1c343848aae832b156c2ab83c70e0106460ca801903213a3e3698e8e9dd73bac7768d8b0496369a776c24f04a2360a775cca7193e093464d46c58c3e17cc3498647101220f441886c49dd331f465682dd19353b9e101804b043d28261a18335067e2822343c01f019638ba341c6870ba21a0a3c0c8210f013b96310864c9dc7185c1134ee187860c9276fc79b10253b7625e8b1c841f07fc01b8283041d3b6e09781669db302ac0714e3f839638fc2b8478d90761e3276bc3df0c2610242c885051c2d078e0e481e2904f20fc4134277840e09dc0144ed5861608ba769c01b0bd93b461ec8065082920ae40f882a9d9f0b241c64ecd80a2058a765c2050c7617b2764c8010e45147e09b851f09d11da63b48ec7907e1c92762c64b045a3b0e40088089d83006400f81009d7f10dc2158b4c908f211c3ebc83b0fad3af61ef8455008e101a75dc5ed0de21a6c2b84eb980161d9c41e870e9d6f0f5c1f94eb5907a1eda759c30b150d3ac60ff820e9d5b1bc47564eaf87ae17d421883f29d5b1a5c2b84eab85ae17dc01d82108f230d1c3b9883d0f213aa6097816281d316dc1e6870281cb039400780e89d4f1bbc2d986db0e013a960e183b502e607ba0fcc1cb03f13a8e2d786ef07821c0a750c5151d3f1c743b0416b961605963848b2a814f0594008816a814b029c00680a49d3b01442014715803e00642da81008e27002c38a87129d3719942354e99815a1204071442180ee108274bc6ef0d921c042af869e8e9f20ec3a7442187c214ac31e84209d2b0f2c3824e938c121002748c5f7041d39c61f08e709d1f0f1c37f4e8d8c3a193a745c2c9064d3a2602881668f2739ec3c94e87907a2022382c6ef0e091e5640f87949aa3016402d80571d123a1c67e82a11aa13a2602d805d00ae34141508d949d0f3a1c02d80550216365c73bc3e11ced3a1e08580571d0e0a846834e878c820154742c4431cc93a0e1ef820300a600a2246c60f091a1002740c48909a520b6740864c903b20f440e47198e3220b2740ce7b101539fe30b8053080939f63f987b29cf720fc3b44e79866627ca73bc5250886106a73ac4451ce718cc7324e718a4a110c20f4771809e0bdc0b3471b8e361dc23a3c71b0e8d02c60e780b09cdf0a7c14d838c9cdb0f8420d4e6587c210723aec3e11cc9056e0ad875c9cd712b4734c71f0ec5399e33186909ccb190420e4e1d8b1a3872731c3ad03c11f363e6815b90921fd20a6c15b029a00a20f0c59103c139861f084209cb7072472d44e389c6141a397c8350e5d39660e48e589cbf21243e647b1828a1ec43a2c81f0e89205e41a88168f13162c24947218e421e2272ec83f0f591f9e320823a8fbf21243ef47d18eaa1fda38fc71f0fa11dfe422877e8e3b1c743f1478f8fce1ff43c74e5b8b2639661d381e29c3f164c70f4e578f0a20ec3ab46ff8dde1bfa72ac64d1ca71eb441f880a9ca3072c0e781009c9f198c33f4e4d8f0a20ec4234e4b8b9e17443484e4981b6078a723c20704120e32722c2431b2138b61d88e2c9c871c7c39f81109c831e7c3aac8450ea907ee07f81fa9c7f04dc0fc4783908a1e0a71ec3e307ca15c271dc4db09e938e626d85149c6f0b2471ac27507520e32719c1c10b0e0752718c3ab02a6385a717c1e303be0eac0b34e2d858a0c42715c613080d200641e87728f4f1c843d347118e2220042e64e29825e00a2713c1cb03f5210e42288429c4b1e74711c8490eb938862e68809107a200270fc1c901ba38761d681e29c37070405c81d71c33044439dc755108a1cea0f0c1c902aa078270bc1c903c138560e1859f076607ba709c4670921) (q (ReplayFast.packedGroup 6 0x3e32805c72910223dc2804c5f3005e401e0d08e1a8813185c0298408a00b02b474d4f938e523e4a801c03301193ff603c8ffca00315c47ffc13309d13ff673085371cc93d5601680571ea93fee13082f504493fe602984068a43148428d85708e8b1d141084ff7833602327fac5011d393fce30b844f10753fc6304845110753e160288f849077013441d4fef88f61f243f4426984d2182c7f6c2f304493fa616c8fe89fd7180c75b44458c6611127f4c60104213dee3018f7a9fcf119c3334fe585920ca23c9c793068d1d163a281449fc7189c1164fe186560c24543423b80f208ea764c62700b604240458ec90459111622283029fbf18cc32e4fdd9fba08ec2e782251cdf0ba47374fdd851a0bc410f428b85160e3214ac2f105293f6e72a8eb69fb300f416b82109faf117c022826b1df13f5603083091ead3f4e3eb87ea9fa33eec4054fa99f5202827e7c2c907860ca27e6c5cf1cc93f2e30582228e371ed438d8210852b0a5410f4fc99e4a089471b82229f8f185c1124fc58c2e088a7e1c28f04453f06022821e905b3aac2fb882c9f7f39ec40586489f7b01ac12d809c9f7739ec108476d88da134a3a2c7450ed93ee6023845701413e461848f909f6f054c7dac3ab1f67164c70b4ef1807e17dc325880b1cba39ec75b8eb108da09fc7784fb18bee19327b0c03f07ea08442758f608937188c124822c892b12542ac849a9f5f18b40328fad900208b27a8c5f51ea22bba27ec80b1cba12f475744f989fa13e27d0c5f51f413eae38787f69d1304bc744427d84fa17b27d4c54b01393e9e28284089f4b11bc757437586ea078a7d1c5f10c8d3e863d98aee8f6f01843db4f9f9016191a7b6c0411ed93e7672e880b0c9d3e6e1e68f998b6e389a7cbc305045d3e562c584909f2720443274f918bea08ba7c7c14f02713dbe2f9864c95df00e47b74a658bfe0fd252dca5b14ca05cc5774a5b82ee05d452d4f8d8a02101a7c5c5610b813e261d38e168ca3164c0ef464f8ca2170c3274f879012191a7c2c5051c553e0e0368e6c9f0301b47244f7f88d202c2602cc03180a15c27bec7170ef53dee2388eb69ef3181432e4f7799fe041c6734f759ee217d401e880b1cba0fd27b8c5f50c953dbe2388eae9ed3196437186e70d3e17b27acc0c300513d2e2d88e269e8f16341d581e29e7711c401c85f51caa3aba780c069036a027a77fc58d03bd3456250849f1a293bce2fa8ee49d8717c43244e918c82107a724c633083d38be71e8f588477096411d47778c461dda716c05b1de5386e2178efe909307247174845873a386a1f9c3d707e520fe3118ec2907b016c7a3483b87be3dd241cc0711ee1208e0208f6e9043019c7b448078c5e3d2a402c30b10711ff602d883e8fe70f6478047f180ca3cea3f7c1ff1d2107560e081d483d7070c0f541f1838607c23edc5931c9108460ff821083af07040eb41d38382074a1f8c3d707e11ea61998e2c83e7070c0f941ef838607ba0f6c1c303d908c6100823084530804114441587b21052115c201045507ee1e481fa8ecb1ea43b2475b8f521d6a3a0c7a90e811e6e3fe87da8ea31ff43a8472b8f361caa38bc7f30e2d1eee3f987ba8e671fcc39947c990421f223e0c8210f811cfe410873e8f7f20ec3df478590761e12387c8450e1d0dbe422836e8f8b21143e2479990921e623c5c8490f15002e41e800a8d2b208c34a45cd900e17323f6c8050b9915563f885548fd71fb42aa47e98fde15523ccc7e90aa91c3e3f5855486df1e641b7400b8e1e002a38bc71700153cce2f0867e9e3307247994ee380ca3c62181c3e10605147e1018ee2841f17f410743e587ca147a74dc3e31d353aae1268eaa9d3b0f7c74e4e7780ee39da246c3df09193a4e1ef8e929ce301dc7384e1d8392387209cc1cd02711a7e378869e8e031bbc38047038dde1c0a235c3e308d507760e481dc83bf07240ef41e583920792113c203044d089610182248443080c11042238406088a201c3df080510261ef84088ccf1bcc333441f87c2107a169c20905a513a61f284e8843f080c10f41f7839607da0fec1cb03f907d60e581f4880b0f7c202440187be10027a7c63d1e9d3a9e1e38ea681d31bbc0744e7f87be39fa7bac48b08090df61c1837d064d3dce0be80289ee3096c08e80a09edf09b47b6c123013908be3118201106e08ba7b5c44b1cc93da6136811d0139106e1f0850908353d9e08e8f149ecb007c06f4f6380da3a1e31c8e64865b112c1f0852306591dce31087731d0e3b9271bc3c31c6d3d8616a81669e631fdc2dd477d8f361df23dbc2471e611dce10083d90ee61edc1178415060a14240c94f5f88d2125a790c31707190fce01c80bd07e53b161008ec49e13011c22a8ef88f673c243d94835848e20d2761c2470cc620de761864c8477081411d83171cdd1a1e2c98686903f0814790480f8d261b1c41b881f101e1922776c63d1dd93d763fb87d5908a1f523f3c2590fcd3d6e72083d09eb33ab42b8813709d10fd61eb83f49eaf08041174f318402188c7984f55820a022a3f3c2050fcd08b6100822c8fc715543f1883b0fd91f9e18c87e69ea717cc7724f218c7e3c827a8ce531dc93b7e3958edf0c953d0e0db8f429def01dc77b44f989f215c27a7c3e100ee14ac20f4eef80c23bba20ec63307c201b420e4839848a) (ReplayFast.packedGroup 6 0x15745f6468190561aa22b5c56b182a30aa2b5cb4521ca2d4a2aec56f103e15742b5823d171115ae5ac881f0d0208f459f82a10ad62d3c5998b4521ca2d4c871844909422d2a2b5c81f047a1a045ac8b3f054215ac6158b8d184e438c22484a1184515ae40f823d0d022d6459f82a10ade15942ae856b049630546c490e3089230141518d14967f2ffc59f8b41047e2d125acc81f0d022e5c3758b58972f08f42b7855d17133fec148804b00a642225accb9705420a8c5ac8c091712128c6c4824f18a530060288f0e96b32d3c59984a316b12e5e60390e716a52dae1598682903f302c159881f18161334341481f972e43d46058125047a30043088ffb0522013c40f86eb0dce40d240fc23d04420b540e781cd1d062dac5ed8be917420924128843517a22f5440f90bd17f62fd43498a650e331c647a44c01a1ea3f7c87a823d18012e5e87a823d001a3fec5cb8fdf18031bac6004b97a1ea302c11e800d1ff6048422c8443180e300c1518c0909522e265cb824f1711300e623824f180543d63408b3a98171a0459d823d181618447fd8291009e0884160835b06ee0e1417e86e717aa09445f44c0b847a3f7c37584591803438c5ffcc01049609145ff4c01981609046004fdf979a093c5f44c2b9856093c6004c1584a23f7a603d0f5182a090460350f58492093c5ff50e79682090c59f50e5849a094459f4fdf96a6092c6034e51835a027214bc611052e088a340cfdf047a1a0431a845f1ef11a065e8868117aa08f411f8e509fbf1a0411e8bd517d20934728ce5117991a060de86809ca301147fd46818d0208f4728856f008e15740208fdf2113124c3414fdf824e43927b6c6051fbd3946340823d05660294006844b08b62f847288be509422e12340c23d0ade157484490f501463db404e90f708aa124c87382b30d0143e60b18300a1cf07340e790e6a1ef07340e785e30bca00a287ac06b21ea1bac5e68bd104862fa287ac23d1ff54226093823d21c93fee14890888a0b18547fd41698a0a05a23a2c60105ba1d12879c6eb05f93c9e3198f26a1e3182c132865c8e4f1cbc39347698ed23aaa877c541081143b6120808aa1d7151c29a8418a1d316ac0f84c618be209243254c099812093c6304f0f839a072478750e78baa175c01450e588b60292871c6351ef138860a08e20a1c304fc5d04fad839a073c1ef804700512dc67d6880896d707340e78b6b1d0600b40198b70a1872f6c2148be0a06b0ddc1c290352186013c17e4b6b806200b45b550b7809e42da86fc0150bd943763178690a1b7113c24484ff0801436602e841482d30bdc0b450d18c1e434286bc1cd039614940c750d58c3e19323b8c7710115434e307844f21a3122420250cf80b2066c04450cd884e3b92865c475086a3ada864c509060a3cb602c819b1e59431e2918328a18b3ebc3b350c3839a073c11182030baa00a2860cfad0ecd42fe0ba81ec9f93190403c8fc8a17b0bd4110503d817e075a6f0c4bb0aee02fc0eb903d1bc142ee3c687a0a17315ec82850b785ee429285ac3df07c612426f0c57720dd19ce04081148cdf19cc3378de0a1670f142da818b03f142c62bd8e04a15f0f140c181f4a15b12b4855c71f0fc942a61e2818903e91ffe3a087fe86d3021408a428981b60792143c28906d20a1a702c39d0172075a66ece0519ba10a470550a7884a10cc6614e218afe1a9c37b88471c753786710864a996f32dc6f282491bc1429630a8226a1470f2c850c6d10b661c0278cc1551e31422e1d5908aa07f119481f509f89b61e6284ec2330655426e1e58702a1331634718509781aa077a726ce4d20e542561e0908ea1271a9c171509186c641da847c3a306b20f52846cf4f1d220c9a845c15303b942263088222a10f04cc842c69b09d1420e1de908186b60f5283fc6d30e0141f61d39054a0f70e8c7904e4d9c9a0b8283cc36d05c141de1d383d4a0eb035472d50738cea160c37b5071827613ca837c46508f51fb638b87ec819f133c81d40c5819e0314014506d8ac2125a835c60f080d41a60b6832aa0cf0c44832c78d0ec1418e2c68e16a0bb0eb482e506189ca04e2173c7dd0e420b9a82fc75b0fb941762c69038a0b7054c17e505988ca12c282bce69096141561dd835307a941061e49040a0a718f420c41f38b5205e42068e6b03e5414609e81d4a09f057470b504d8fae13c2825c5331635412629e8b18a08f16347c450458a7a2b72821c53d143d41062d880fb1c4d40fe23d903d8f921d6281dc46b0ae140e606981e28e9b1d543a65037809e087a81ac60b044140ce2c68e58a06316340f1502f80ee39b2790c3bb06a20f526b2c73f0ec532ee1e18f21055932366b28cbb00ca018c6464cbb9aca32ec0308c929acb016402d805d1ac940b6305804504453e062268f809e4f182479347939fd20b643c9502b83b615c2814c12f0362064a714c06f1c51409e316822c826304c416947718e5220447b745038a061dc26a8c08d1aa2023a812c5af0e01408e0398e8694cb13bc53250218066386a80fc6230c9940762848418a0371c8c400849a891f01342478404a033012c11150178e462004114c3090451405621e84069ff3185c7fc50138e52022a134c04f04d13d863018f609f93185c0298fc8a023013c30a82f70449403e3f08510a01b01342014f8d887a))) (q (q (ReplayFast.packedGroup 6 0xbea721c1811ee538d603380a09c372b0c8688a4c981703748834bd189822c525c2c40d1b7128861e689ef81d63e624d2ce430ec5210e38c840d0aa614623d2c0b3220d1d460be90608e33130420684ac8def03bc5c24219839a0b2c71a40fd81fe03f20abc21902ae0bfa144c15905111b7e0a5815900511a7e2c1867520dd0fe62778f7486df064c0fc42eb8cf60fe205ac36f16562b8417580b48ccf28840bc89ee81fb03f4014459583f238fc0c940b5816a3a3c074909b14ba165c56185951c461e747d3854b08ed1986166869e86df2cac57082eb06dd16ce38c8a648abb00bc0d082511c350dbe34680b506de19fc30686110c0a0bfc88485370a9604ec3698a2515862c9c57c847702ee0ec47d381a709bf1d443d2436f87960bbc1b7868d0d1e02d420986570d620fe410b82c088ef289419d8af8882726ac4d385ec86df02d434184d5163a2b0c33a84bd1b8d0bbe16686ad1d2d02d6177836f0169104624c844f092d0dbe1d483cb0dde426c37f85651c8e26ac1b786790cf630521b7d09b13560ea41e586ef0aca391c37f827521b6199c60a40b585de157433483cb072a1bbc84d80e90aca165c2d98e371c6a29741618b1d14e602d423280ef097a070c0f8875f0ec60dbc38f8661096102d64d489a5163a2be45398b2708ca03bc2c184bd02f2070c0f88c0b0ebe104420987c510861c3c7f384770dee138426f8039016a17fc3f6455d8aba199e10d82af0cae1ac430c84551dd62ab22aec2ef213615942ae4595a1ae29ca2aec3a907961bbc723827521361bfc2b08667135630521fdc2cb00510bbe17783fb0a3b19ec10d86570d620fe21fdc68d0d1e0f2c37782af05460fec33489ab2056157455643fb87961bbc28e856517da1c0437a83fb17a114764d5902a85df135434682af05460bbc33e82910c0a2c7455684bd22010bbe4d582ef0cae1a3434783cb0dde40ac2b28bed0e021bd41fdc6df17e90bbe4d582a3055e1a34347827507520f2c37782ef17a238d481582cd0596086c14c83fb200a165428e86fd22131ac4376451d879614725e8cbd517a22fa41238aaca0570ea471a8e47059a17b2177c9ab0d1a1a3c13a83a907961bbc0e48e351c8e0b342f6821b0532401481585570dfa385c17786eca0570ea413a868f07961bbc0e48e470d1a38d416685ed04360a6416583fb0e02072437786b10da20bfc274902a8a3b1bbc38085710a3a13a2175cae105d62caa883c59303c944163aa90d0a207052c01451019b8a36241218d96a1ff340467f82431a1109f6723827d071929761d983b114b943f60258fcaa1eb078c70b80491db13896166838c8d6b05e40f543fb87f61ad430c476b902e1daa004c00902890ba671283d085170ea4174828aa1cf007c0c942eb85d62c2a871c69b0bd90bae871835d069e0d7c33483950662289457c8aad076215741e8879f0f461d5439f82eb0d062b0c86890f5149a0eac61342eb87520d7455680810dde0f2c71a82eb21fa077487350fd816630ac08a8a4d097a037458e50fb81de16a40f850e386ba438c16050f78b6e0f3438250f587962ab404080b3021a03ac0778f9914e5439634785eca1c70d3c1af83950662289457c83b107a21e7c3d187550e7e0d7455680810dde0f2c8728b1d21c6439e5268fdf0a822c8a871c2750752072406e90e2a1cb09d41d48c23097a293408a81c90166438e71a82e9053105362c8814ca0df02f47f3c4bd20dd09e613c8fe6a1b71a347f350d781de07c2629c76518a53f0e0258fc2a09f0eac82750d582f216940f750d18b0e38121fcc3f90c3108e62f686d504720c9a351c6a310051b5636686d50bd9433e1d58e16a02f02f43394fdd80c2405a0f9c3b503e5095612a8fdc98c3188c6304de1873a378211dc64104753d462158f509e7710c479d4687801e1a1a85fc61d1f4538862f990d4972f18045cb439b8736388285ec5a5217d416e01790cea0a30eac82d4f7b873241426a8c02d1aa100de01b8f7a906b067441a5035873a40d2615c3a118553fae01f8feaa15b0974871502780ca409a844c07721ad299601e8a64a0e70e7c8395039875a40e2827c591209d3e360288f8c852b012c14a4eed87c23bb23f9c0630fe541e61df8f4a8fb707243ed41fb839607ea816c3a703c130163098c049f8b014c7e2426b84d640b2748c0791d21147e029851ea07b41e414250358b0a40f20a6ce1703c602ac0a64fdf8afe04fc1d081d49fb316bc1e387009f4f0e441e84f618b023812611c58518453d26069908a9e53035478c4183878a0b240c1834d1e1f1b4c1944ea19d4207ba77dc1f11aca044a769c3ab03c13ac62d2817503dd34562db83cd0e01314e232857d0aa9311e0c183c5064930ae2c381d6984f164c0f14c238176075a60ac6cf1e510dae035825b01410c5602282631ff50c4e18a836b06251a2e32f868a981716a473581ec9813168426d90ad0a25126e02d849a980f397473d8f60980b01447d3441d88ae1072601c03f0c060fd25ffc6390d212e5e16e8210971b183c86d4b8984c20bf25acc309045d1c6e301803f14ca0b7438d4b538bb219fa5a7c03f0c063ac25a5c01d1da52d165a281a11df61dba5a2c6031fb12d062fa901e967f17d475b443b88764342244c43b091239fa599c34f06be064214bc04b052d207e0298ffa8abb) (ReplayFast.packedGroup 6 0xcd41628ac3072e08341d382e10ebe1dfc3c18287227a0b7c0598d6485c30ef4561916b20ee0b941b1915514490a1e1cb877f0f060b8414342e5877a0e9c8b580b5020641dc1b186c1227229cc83687db043e326a142cb01016a2b84561820d149a02e41cc8e1b20ca1d643ab86f50f021e14142903d06da0d0c1729179144945be162916e85c70e3c171519b81b6077a8b5c16522d53aee31e8ebaa333131408a5197828238ea8cac7610f1a435e162833721ad464e22d8f38a3230cdc1715159a2b22b0a51cc38f072628e28c7c33305d1419e52e80b515c229cc5938af921f60b14199817920cd1ea619987a8a31b184433e516f873245bc0ea4e5788ce15c2188c33706211abe1cc81d51cae1aba580cb01155945ce8b9879ca3170b4419351898bbe17943484b01855e2c028c3c80d0ced12c623284bd096145be0a1916ea30b0b3c1944f7d87b23df28c1c175034d46061aa8326a2ff050c672517d81de29828bdc0ef217945e60a191758a862c8a8b8c6330bd941be1b983289efb01947be9026960329345618b0122e241bc86851739c4629cc8a68af8a2e32ab48b5c2b51615451e8a38756960345c4526916b22e645d45808af906662c2a580caf915860b141d090d10eae1d543c2879f0d5e45dc2a18b00a2ef0ec47d35175816a0ebc0b581cb0dde0f342db8f9b01d242840fc911f032604d4154c2a9071945ce886816aa2e30ad45565137877243ea85dc60b0449424e14d837c8f5342ec3d446af8286424a355c6af0d564392170c6f505c142ee85d83d083ab0e642c0814303a943561da90d4a0cb02e489b90d09f8f014c7e34ae982f21694188906503dd2b268b88ac9067e2ba28b8c33506722b3a8b7ce5705c545b60088019013945ae05a8ae0a25344a46d346c1944a1b045954b8997120c02872c68d21c907ae0f58af8a2d300340b148ed81de23b28b3c017001a038a874c5ab077207ba720c3b921d102d605a8e4106b602d2836c3c920d902d68b388450169459e8b3816a83130eac0c451678746448c05a506d808203fc03481f4830741b41e840b58306459c8b4834b016945a60c183c322d245ac1199112a2d7459c05a516982d6459e0c1916587860e8c1a483d48313054c80c908a830706240c18e4186ba02d605a8103058111de7208fa683130d6c0c1caf914e645940c18189079611dc51281731aa642840c8447788ee2c2a0c1c18322cb06241e583a307a945860c88d52831305ac57c91610746062415a81eaa2c70cf46a941eb944a44e40f5516182d60ef48474189816a06228afcb5d22bb1bd45ab5155955a455458e515b85463a3a8acc6751639455e13d80cb1efd455605e869f097a1f2c3a08672a2a71cfc3395139944a020455641eb955a29cc1da8173229a16a40778761225e07ac3a784bd016644e46b2cd6516390626539818915f14546305860705fd06265618189149929b60bb817314d935962c9813b03c907ae0868d6503d508760ac821d05fd453e17c9145044544c6308867e84730b2435886ad04713b1e3798ec6831344c486841878312061c014514d876a43ea712c6f11c49452e6538c9d0486326a885c0eb22150a262c983ab051145263b091478e9e069a881d04f075607242c98fb70fb61a1c88190cea033451480c82f8a0ff0f1c83f514585f2185417e5143878a0c9a8a0c077032544fe71190bca27b02f433a828683471d843a781a2a0a341441bd908ea27703946795139867a02040d14cbd8b42397c3ef84b10aa6145265cc46f1fd532c665c8cb1049a32f289bc7590f020a1a89ac5b71c7944ce26d8ea18b4a3a82898c3b50f491d363a681aaa2571604895512f876a3bea406c817101944b62c08393225704fc0ea51298486364a0c1c1831615449e2ee85e30d21449600a802702c5448e1df83d49c6704146754c238742308a365c3a11c65139e27386cb0d5a198264cc6c302ee326205ac0b505622c2a66ac42719a9448626a8d58a23f07e40378e2680830274020804303b944762af81f88083010404e511b8082027a88cd119049609146c05119993a08fc64d5117a22e091c1228ca6a22f36641288c9ca22b1e2c3a9511385921b4c193511180d2064a887c3c107a93c960358f24816b0f3c05a4f9987963e62886c6d31a29442e0b681fca1af05cc1884f8782da07e2360c5ab1d491af635e86c10e223e1a5f2c4c10225285e1648eeb1c6e1bc486b40b5816a1be40b540b597ca0d740c18a2505aa040c05a8b1509ae029404184c1194902160408085142d441e1518326a1b70b2c17d50d7859238dc1e186f304713e66347868d20550da626283688f4b3c7487d427d8726308a0c1c35f030607241d581530f4a0b2482882f90c2a0f0c164816b05de26ac3778e8f0d1e09f23d2c7090306054c1d58be505aa040c05a816b15862be458a83b10982211453990fb01de1d7c3b187c50e7e1a7c08887a5163921161e585b71f3203a20c1c84517ca05ac70d818320df1d4c53989ef9c464182422c70917ca0b5408180b502d6386c5618a4d15f22c541e587530b0e0ec471184c121f621144f78a72a0db1e7471190faa0c30ecc87d4be582060b5438480b5162a05ac26084d717ca2be4157906115592f963778be51c6d418619c8da4a00b08241fd4f99854a389a7b9c55720d93bae1d4821b0d62)) (q (ReplayFast.packedGroup 6 0x18b42d0849f094a2f0c0908ebf177e014c89c8b9f1aa22d94055828f0916038a5cfc1a10a022e7a89cc44f1ff13afe21785f500660fd475b84db1d1b38e42be87e28f2b108c131823d16aa2ce42138eef16922cdc2808ff8868f08f430d8f57100220243bc87950b9e099413186f31d1a44a4157867f068e44f45aa8ec316ad0d1e30d8263047a0d1c5aa8f0b16ad0d1e2e7861b033e38b489c83469d1b098c11e8c49189a3a345a68ebf086a311461b805321a61b8462591538dea313a89ec263047a067c217834721be0b5428f513985aa00ac113512996722f145e4842f1d19448e5af8c510852310a88bcb43182210a46075113976a20d4638510f8c2e3e32880c42717c543fe87f842b086230da87fcc45084e30e287ec63d0a561b7287bc525205d43b658a84bb161d439e37986f104060f7c30b85eca1c718843118c10a1bf312461d842916a94336035804504ae028285cc5f521990bb61d381dc82630bb4098509d85b616ca846c65f050619da833c2f31dcd41963118ec4a0a3452c12782491b0140f609f914722553e663778f98a00b0f043804f8f8b620efc0fc4f6982e63a9419b91489e6b01a40218f349ebb0e141bf83249e47040c26947918f223b8a76ec03121d93b461478fc49d2f0a3c87e4d938fc61462316c62d1da1360e6c18d930482327a734c3cd03f10b861708ae09c672afc33a8b189c372b8c3538b249bcf00648b449fb953a27ec04189ce83a7074c6f1c7d10b75377e3128f229bbb15d42cc8e3b1b973d742dd4d658d963c740f74d1d9ef63c747584d19879216dc7cd81f902fa03f268bc3cb0dfd344e31984189a1f15ec4df4d03869e444a67ec35920a11a1e0e486868d6b0ed435a4751874e448a0a4c1490ea12e5e01d8b9699df0e6485c4ce3806236223b9c0650ee532d632a8f68996301dc8464c7985f63e1417c4a718a9614e420f459d8b3a167c2cc8a70981713fc17e4bd187663ac25a5c017001a037a5a2c6410bd91866358821b0c312c1e1bd837105f52c0623a8cee95d304cc0b142cb89ca0b2a36fc6df1c2d2b260ac840294db182420341598756056402681dc94c30eac80282fd05f6080c36f4a5d8406081413940d181a200a2165c2cb1f1d28e67e2850691db44a46c147dba1ee0f347a781f88f53360c1418da88f070dec1b883008db30f1c36c918a8f03340c6d2810719d51aae355878119de04146524781820e042463a477f80da011405046c582b607ba355cd0719c6042c63c469d8d3a1b143558243049e32c2362c69d04a2091c65846ab996609246ee469d8d3a1aac11f824b19611aae6f38241198d1a766f18ddf048a32d234cc5db09d10fee1d581c91c8e0fec1c6466781aa309a154c6271ddd07ae2cc85108307005c873413586e21c02042c0b50552021409a8b0b14e6060c5704135826a2ab20c2c185046e0caa0b2cee7206e0772042c1650cce02141d3813505520d8c0f5466786a60592306c6050c1a1bb21b2c3b523290c760198b4482cb059404283a7221d0b46037818e826b05941e5831d0dfe0a9415190a1026a0aa457c87db0552199c1b2854b0206135c5e882d08ccf06443338cfc863b02d40b283cb214204d415a82a90d722be434c831c85a334741688d188d3329cc0bc8b2685a30c2c68b413582ca1b4c1aa909d1d1e02141548ea7032a0f1c1519113230204d4104837305a21a640d88e168d331a3c346818f1c2e00740068b4b02ce196435586ec8ccf29b4333465781b205440ee4411879a44348508192863b2be4585839516162b84175c3b10f510aa64228164851b34541d39123079a16dc0fc831d1f3603a40e486ef0d3a0aa2142c00f001a04020d9ce3d21c615c2042c0b5050a0594377877f04ea0f2c3c18331108a1e0438086ff0aca0a94346868f010a06cc1468291071a2974101869911d906ce5808165047a1dfc3c188450f020f2c37f82a3016a02141b382a506622be451c8d011a2233fc187824119fa06cc63c4085960205941e587810dfe1a3c34682a30e0215942b085570f062114850828504ea1bbc1828357010a195c175828d051e0a441c682d111da104430584128823108c0b286f90206104426a8edd1b9a372c3628dc491db141430a90de85d705941e590a10f0621143c086ff05460d5c32b868f0d1a0a9447682eb05a23a5a32bc209004a006c0c7832e85d72c04042828505d6195c20948ed8dd21e0a042c23d0206029404284d717a23292175ca61159243fc17588ed0bd929765748a39a2fa28e452e917307a12ba668586f51a1d2b2608184d717a24402530c10309aa3b74880478382ca2c043bf83cb016a0a143c08d150dfe0a8c152868d0d1e1e0c5648d030fb703bc539478382ca345485080b5064e0cac10482d1059e1e0c11e87db051e298488b860b0bda00541124a619a0638cc64f47dba232364c6c18241193e1e0e03481b5031d1e060b28b010efe0f2c85080b50d721b4c564884515f2419c5678b07096229823bfc2b105091b060778d128d3b04d4169c69d05a512c61628397876a2ba21b6d1530eb10cd62c981512335060e1c783b3067e060a143c3ad181505960b2828716150b9673484b0850f0ac4143916b02060f3c16042e1955a08345614287816a0a1c57042df876e16ac0b981a3834607ba143c285161645ac556907d15f2) (ReplayFast.packedGroup 6 0x193480f90e30842307a10bc23d00062f5c0478215086a17d478f84eb045e1ca4408864d203e171460e8217213a2e92117c23d00062f5c0478215086a0bdc3bb822f183a29945d2422f886a17d437886ef00b608bc3f88305034243f45d442f78bea10d478f84eb047a000c5eb808f042a04bc10b805b045e1fc4182819917c614948a04217825e013c379856d0716158c2ad82031822307c1f08f4f1d76152c10b8166842b10d42fa8381070e1ae430f83270c9a202c4048e5d10023b546088c1d00ee29945d285252051023e21a85f5006608f437986f10c2a1ff430f864d101620244088e5d10021ca478f8eb71daa13ac23686b7042a084c17b8685174a30640d0841b011a023c5b6805702063b645c547fd8c2a10d42fa86f30ada1bc41c585630ab6080c3fe83e10bda3aec30d864d1016204472e87291e3e1ddc27582f70d6d1ff63708c508eef307c5da805b03421fc23b9c6f30ada0e2c2b1855b188630dc1f08eba8c871ff43bb842f00ba185c5eb823d0de21dcc3218805183a13fc35b82f7107a2e92402d0e70c6e307c30d85f31ede1a4c4058827100a3fe42278c1309420a945c5480589d6140435482db1749190e20590e70c8a190c60d86e1183a17cc24f8c13089e3fcc7fc8b6d0a0200b48038ba48ee71ddc3fe90e717ae000c40286370a4e1b84873861b047a0de41c387731712147c148828f178a30a461a8199093e2e7a61ac42f00ba023439488111ede31846354c29805a00bc5b14bc598da40245d84b9f885e2e7c7b78ba79f5e20225cfcc5b1766113c0d08a188ee710bc873861b025e06c42808ff9089e2e7c62c8c5b095217cc5ca806f0ee52e7e2178b9f10123dbc24f8c6c973f200477184a1060a127c0c9806f173920163fe8777085e0174873861b17ae08f44028b9f18e22dc47b74b9f8c2e1bc427f86b705ee2ed441ec02f03423bf43274805885e017441f85f10be6129463582af0a3e42dc16a8baf034220f23bbc7fd04c62f5c5a18065100a13fc7fc84230dc21ddc5af4805a1ce098c1bc838716ba17cc4028ff90a022e2428f829122b920160328423089e20fc5a88b5f093e18dc5ad416980a605a23fed0e70c36185c1ef826317ae08f4379856d0716158c2ad82030ffa2d0c5a68ebb16be0c2c2528b571d8608ae404880104551ff640287fd094a312a3fec80517ae158c30b820307be156c379856d07163aec1bc8387221e10f47fc84ff1712147c1488c190ffa375a402c003100a17c411e8bd721ce186c6088b8118a21b848a94b8190263b523fecbaf0ffa31aa402c0770a4a10f4736462b805a042c045400384c608f437883810dde0e1c192826500062d1c6068c2d177a188c3158c35100a2e046108f71173e0d1c6124b9f8c46016c404881110023ad43948ee3082a05dc3f84b8184c62d1c1328c2d100a188c02d823d0de615b41c585630ab6080c1ef861721ce3aec31b8c2518622e04404881110023ad43948ee3082a05dc24f8d5118523fcc5b74b8184c62d1c1328c2d100a08f45c086e118652e063118f6e900b10d42178c21184a18f4873462b84c6000c5a38c0d00b62ef41328c2d047a0de41c38f030ef6200439488090c5620142118435085e3084612910f0a3e302c7fc48059c4230cc85b8ba7005e3fda315c265000630b4606823d177a3c0c40088090c460a447618c2e883700b42f890ca844f11d475b400384ca098c11e800317022e7c60b8bc500b618ac76a819f0ef61ca46468c3b0066023421190df107a0b5420d82af214a089c63285cf203a201220dc00d009e2eb420d8eee991b099460b819f055e147c16a883c973f000c5c0838707020c942528c8d17763064186819f0be22e7c5068423086a303c75fc5431ff1323630f8b81047a3b5440088091d862ffe2528bee9797304c6078c11091230625cfcb9f1787016c41f4b9f97760c340cf8af10a962832252c6f309492e0e37986ef17fd2e06132826316aa2d0c59c823d1e06200440480610c46098c3bb8649084617d42f98b4916ba2cb627f8ff8894b0a44898400384ca0e1c1c0832504c608f437886ef000612941a38b5e894b1bc437784a5183e0d1e31e8346894b016c3ca861b0c7a319c5e587b7033e1dec400872910121fc462184a508463fe428084ff22251fc621a90028f2b016c1f086f30de21bbc10190e70bda17bc3ca87f1068e2d645e547f18de21bbc3f847958de21bbc3ca87f1868e319a3cac6f10dde10d462183478a461b72001c265070e0e041928263047a1bc4377834721ce000c891911721be1b7487185090f2a10bc21a8c368f2b098c3ca8b4c800732343f8800316aa2d0c7c88b4880071fc40018b2c8fe31bc43778bc517962f045df90e30dba142420a8f072171000e184819f00061fc43db8c4880071bc437787790ef61d2c3948003011a142401986dd18852cb660b8bbb1822303c0cf85f520410d1e1318c8d04ca08f430d8347182e2d0c5dd8c11183e10bc31b8c1b165a1ca44088f6f0dc23072596c19f085e35440468b6d0066303c24f8ff318250d1e30d8263191a099411e83470c6e319c5af8bcb18a210bc3db819f0ef620043948809094b35440468f6f170200bc638828f216e2ed21a3c263191a099411e8643068e0c2459c8b2d178a2f045e4842f09522e0c894880b1012204472e8eb50e52)))) (q (q (ReplayFast.packedGroup 6 0x23c62490ff091201ac0348bc11822019c5c9856307020e1c0498648811f002400080c51f8e011485d808f003e019c034806b024e07f42138bea83fb108c2b18381070e30ec6078b91177e3c540fe8c20818b007c033800908460314340872f011e182c4038747084a2e542548c588e8f2e442548c3e8e5f0d1c73f408fa1fe023a340c0c500121a04305861721fe3122340c009062a312c00f8067172603146228045084600042b6855b044609fc147849716ea39fc2398107015243fc61b8c4900721b8c40380c118a23134396865f103a377a062c0c50002108c244c1270149031600484890d0203146244681803e01a40048bc100d630440338b93012600042b18381070e19260fe81bd184907f60fe8331048e0c2419289c701de2942244c01f03320b54034806b0912109c34083310e8e1cbc1bc83870c922efa3a3c379070e303c324c1b90c911cbe18482470f211a061bc8387037a06e461086499e0a0bf2244cbeb018b007c035806708460e241c0860b100e0ab200fc0450012000400f85d5044a108c0518379070e2d143738beb22020f7c5ee408f9876109462a401f8002108c02280a1011e007c0518379070e080c7a281bd0912031480c821e8913000402284230ada0e240508b71011f00040228423070e15a4101808e871708047be408f80523be47a2813880131df45ee8423001220cc000804500da028c1bc83871f8e3c145a240098efa20f42118001011e30ec73f8ff9103e0d1c62f80090bf213fc6324347800215b42ad881f1da2125a004c08f107a1df461d8617084620ec5bc802d21ce18e4631848918be197c0008fc50406198c60b82010ac60f842ad86f30ada0e2c75d8c671ff213ac73f846d0c363f1c16a827f221e13fc5d68c650d261aa4412882f000e1c443a380830011001e41288290e221cbc00380c0811f1df42118437011e0d1c12882490c921d74607464987c2102c00086f30ada0e2c2b1855b0406014c7e286171f8e439c73f8ff904fe198c75d82d50c7211b42758bcb181a307c60d85051e5e307440c86930d010d1e1f0840b00021bcc2b6838b0ac6156c10183471f8a185c7e390e71cfe3fe413f86631d760b5430d863908da13ac3b9864918b231bc27f8c6d0d261aa441288011e0639dc5e44649a1ce186c3248e7f08da00047e2827f1016202440a88011e5e0004407881f18ad203e2b183e10406156c379856d0716185c75d84891bae3c0c73b8bc68ee72f2c60d865f230e3b0a1a3c00118721dcc6208347181e3cdc03c8e91060a3a1c2848523187e310c30e880e868f188c02d8649101220047ab83051cee0d1c5df830f18851dce1f0840b0de61bc410186150dd2198c2f687731842303c30d8b80811f1df420584230be2085c0008fc71ff21acc04748338efa20f4211800116aa2d247e38ff9106617cc3598b5c90671df45a484231ff213ac73f846d00023f1c16a8fc504fe2ce42e485cb09fe2d743548829102e19dc4194b3984061df45a486170cc62d0c873863916b6158c1f0855b0de615b41c58ebb16be08042118ff909d6439c30d80011f8e0b5427f8b5d0d261aa441287110cbe20ce40f8b568efb0f8437983890de20e04101877d0cc617b431c883300e60ab2419cb2f086a080c3be8663084610c45c48b4304021bc437983e10bda18e45ad85630ab615b41c58ebb16be2d4430d85f507ae00041c083871cee39b459c832f0a120c3c5458247168e1ba45ae86930d8e20cc401865f171712945ab4b8984060f8400083890ada0e1c2b480450efe088c77c8f45027200a40628b71823a02c25a2cf45037a0bf23becb2f086a108c2e6c6150c2217d41eb8381070e3f3402a807700f201b459c8b4316ae2d743118b8316b6197c2e68b5f0dca0c941a345cd84021a4c18785cd0efa08c2597cbeb107b080c3058002868f1bc43778346904f3cdc8638e90900b01640cf87f08ffb394c532477780663e92331c6f30de20f845a2452b8a4e14aa32dcff90a02302a000c2530001190e85c81c59ca60712295c6f10dde18fc19186dc882b1b9460f41c7884e29920e2c5f5086a3c7a000c2610001023e2f885f318d6316c2448c4e80bf1b94633400180be00045f5405f8caa080c3058003011e2f5c37986f107020e1c87385ed00be3044371832718a20c2c4a2405f80be10a432d897480bf017c3718c4280bf017c607408f80022f5c131820316aa182c32a86f30de217b404786e316bd023e5a1805f87020e1c35c830b064e2512001c6f30de20f848b8400197ae000c131823d0c86023c5a18b490c4617d40e28b4d038e000402f8b350c92188c4058e5d04c6105473b8b50882b098c11e8f3b1d5e2cc417bc46d045f012c147821582323b620e3c263038a2d34311823d0de21bbc0e388091002198c7ab8b5f060a43f20e3c5f50c4608f432441c5847a42e4032862316e1023e3218bd7000605b411e808f07b2188402e842f17ba00cc2fa90b9101620244088e5d10023ad478f8eb7082a15f426d84650b4207143f5871d0a2a3b545e941c5838a071c59782010e2d023e3218bd7000608f4101808f181e30dc02d82151daa2004404822f086e39dc61c422f8c463c2c10bc4a51879085661b86f10dde310c3b9852b0c7a3d3c2f786dd08463e5a047cbd7000608f42fa8435011e085410b8e5d1016) (q (ReplayFast.packedGroup 6 0x1c443358aa6809f0194062800900021bcc37882030376018c305804f08de0fbc54a404f80c6013c03280010dce04ec2ad85690a0e316c2778aa880c706ec027803d0276019406280090002156c2b480630c2a141c0e28621042e0fe462d42179f4a394c77941c598aa319423784ef1541018e0dd8065018a000403181c518a9018e0dd8065018a000403181c588de2a92031c1bb0bf6019400480011f862ddc03182268377019406286f30376463462b41bb809e019406281c5042e129418582ab0376317a185c13b00020de42ad80b308e207945508a2f09de050c09f8c6514fe27e41af830a894b013c03280c5042e00247a890b90ffa1fca10bc0010c2a1b9c2528f51042e3f0c5bd42178de6085a252c6f318be085e1488684838b019406280090002129400080090976150429e8a9a80c7397440590b8809f019406280090002013c1f6806308e21292031c3ed0002085c0278065018a0024314800100c61dcc1798611206e0a3c5bd4063800240443f9863b0d0213ac0e2854100c507160e28b570c86317a0e2c00900020a5c59881c516f11fce0008c6b052e2dfa340c5f50bfe319231dc1bb00120004314c46f094b150454a41c5838a3d4a1f7c907011d013e02783ed80ca2f9a113c039044d0aae379918c809f085c03280c50d0211bc238804f037700043058fc30c161bcc33e8b7a809f11c42378001001206ec0278a9707da0fbc03182ab16f22cc402e90b9102213f480942ab80021fca031c00100123cd43f98b6f16f2018c5b2404f88de11c40dd80012022013c032840b001211840dc84a50c523aa40b1916d101e2dbc5bf8b7916ca17fc031c06316b2127c31d8b6d05562df2407c001052e045c403c4a1173518a6238846f0002013c314809d00ce18ec3f9c29717dd18ee2508b608c530004808804f0ab618ec2ea90390445129602780010ab640dc0538167207245b20ddc0012022019420580090ee60bcc308903718d62dec31484610376129406980a68d03019406286ef00022a9c0048a950a8a1c1c551463b86f2156c04a8a610186078a185cc330002241c37986f107020e1c101860b0bda18d43188327183a31c41858a88842f0194062800117561e44340863b154200040048a950dde1ba45d986a714fe15141ad82168d0301945d5855b0ad2141c30a86e70d022eb23c8c00108de11c45d7829716c51a0631086811e762d8a340c0011f8518ee03280c5175618ec00086810dce2eb47a88fc316c51a060328bab0816002400086f30de20de41c3820317660bf43148225002a01142f68461093e18bc5d8463b80020de42ad83870ad2184430a9145175e2ecc283846f15421a9c53f40658c76116c34080650f221fcc5a3824716860a8459a82a309522d6a3f9c68100ca09441248c0d05422e3c15184a918611e4631d854500ca00041bc83810dde0f5410bcaaf042d1d1e40588091022397475a87290e8d18ee3c8868100ca0024000837907021bbc1ea8bd70fe609441238b3d0c762f4a3f9caaf15191e461c0837900ca0f5434080010a9212245eb800900021bbc59e8251153e1c2454647478c4200cc78f880521b23adc26d85a108ca3a32345c05d005e0684046463b88b6049c866406580ca1b945fe4629952e1a9c53e44a5808a0bcc0db916d02cd106e0048646842f2a4c3838a8e81270c9c1228eb280cb1a040498629001200043798065187e17d410b8c69052e184433e874716f9085e2fa8629001200041c086471016202472e8eb50fe62f243458b5b21b200cc20d85091d6e2df4236804b024a0a3c26a82c109a6038c77380e50a8e41dc1a4818280cb1bcc3778e4b0d2218ec03288090c52002410b864680cb019410bc5f50be2085a032c0091d6a1fcc40086290f22019441f849b094a000422d868b177a200e0938f14894b2d1c25286e922bd1e460048001181e2eec3458b43094a3f0c60c8b6d0f66106a3bec1030a8a11b426a468b808a116c77c41c7837a1222049c093038e173c35c80090002156c37785690d161bb43b985070df62c5c592854b0a8a289c595870d161a0d6c5718e1b02822eca3b9c04f1fd91a2e374800906f20e0437786fb162e1514595870d07aa2c32340c09317d5071e0e382030de21bcc2f686ef0d010fd622d81b90911071e04986150c2217542f7862900120de42ad82030d16317c61e8c6b0c8e202c4048e5d1d6a071c3f984a9175e2f1c5cd804f036204bc037802901562dec01c83f509d6078c754468b812618542f7862907b2002432f868b1876310432386931016200c10084a9181e0a845c8468b80121a2c37785370d771bec58b468b8c2a17bc04980090d161bd4632468b8cbe18a41ec864710123ad440e87730e221a4c3be86bb0d151df658990d908b62d723b9c6290c8e202c72e800512de2cfc2a2846d0cea135415989168e8f11b401c87b31d6d024e22c80928d031bec4d9464993661c1c2094093812607f42694093824200043058f4d17e212a45c3408f8ca617b200fc01f085a10a461c401f96a210945a44009811e00240008fc708463fe478b80928013007c004856d97c62cf42148bdc83fb00042b6855b094a3a5c24c40c5800215b42ad8493052e1242049c379070e1acc879408f97d6007c047842f1679023e0048be2803f00242118001008a007c06290bb1f8e) (ReplayFast.packedGroup 6 0x18e00080051f8e0bd437286eb17d600e403186f51839018e3758beb00020014227800900bf092454e40398002001440f803921ce186c7e382d500121bbc62d8c130e5e0d1c62b8c5d0be61a4c22a843d08122d4462284eb04921aa40318824809f00141a384090a821cba01cc4b7000a00e41a390ee807312dc397800587da00143208ffc800b00e41f6883d000a024c0048203009e30ec60b80330bf611bc100805b1d6e1eac3da872b011e022c1228c2d0dd231940e28c63018a189c02f41c587c21bcc37886ef0c72392c2f640c59732128c631405f987617ec1eb82a518c6197c388869300bd023e1f6883d000a024c25b80c50212042c5cc822f16f1013e01c8005001217c40278389181d013e0498039000a00243bb8e5d101631840278251181a3e8c30f8414809f0024002803901263e743bb403987da20f41f08005012612dc06280090de61bc41018039061a30f462f803308e22dec0278c690c7217b430a8c6b011e3064311824900b608bc5cd81090ee1023e186804f054631a2027c30d187a024c1f6883d18be080c0278c190cc61854635807900023cdc320803908e22dec0258009051e087c73082d50a4a148c7e782f3011d013e1868093007230f42388b7b07da20f462f8005006612dc062800904923b241178b9a8073024c25b80c505ee0fb441e8093096e031401c80050066024c25b80c51d5e1ed472e872b10160aac2fa804f0012071480f8c18838b17d402783ed000a002410186630c2a31ac7108dd70dca14ac10b8c2e809f001404984b7018a002412882ab185e1b940e28dd6800b0014027883d169a09ac13f8c370c16024c25b80c50012000410182ab1f86312c5ba85fb08de089c3d788170de61bc47978c4d0c5e26242f64005809e2f8c04984b7018a00140fe82ab16ad023e0478790861b024c25b80c5055507f604984b7018a07f417bc2ab187907f60228093096e0314004800107020e1c225832d03fa0bdc77c8f3708e22ee45768bd3061e2ff217bc00117de0a5c5b440398556317a002c00517d62f74022800107020e1c01c8f3703fb01b4225832d01463be40de8328837706f40514039812611bc2f88bd30c46024c00480390f663aba01cc03d007201b4000844b1e8a1dfc0918b62800b07f41f08093096e031400480010de61bc41018b5516b62d242f8863907ae11bc2f6861516ba0c3459882f71f46202c4048e5d10623e9453283f1000a2cdc35185c707f22d0c1478ee705e62d1c12381ba87f318e479b8079060a398428485230d8e2d7a17bc2f716a90c362f88aef1cba202c32382f78c460a8c5a141fd812600240fe8b551692187417b8b31061a2bba17bc093096e031411784a3166907f617b81fc861b397418641fd83fa01140008223051e0114000822304fe17c4049800907f22dcc23990bf101a3cba1fcc0450002088c13f861d0be2024c004846f07df3cbc40a830d90163e8a0fec093187611bc0fe42f780da173c7b541fd812612dc062800908962c3a049c04f17ce0bdc04981fd1892102c5aa41fd8002182c41e8b4d08ba3d3409384a51899024e17b8bff009e0c3462483f9009e024c329804f184a182c5ff80010de61bc410185ed121a000410186f10de6182c2f680151f96013c61b8245182207f41508fc317262dd41598475020a2182049c009000243c46128381070e18c431a8c5101263042186cb2f05ef013c17b830d186e2e0c61f430d85ee2f9c18683ee883701a472843ef809e2f8c1f78b8316b50fbe2238f6317e10c365ff804f061a0fbc1fcc6e922a50fbe0278c2504a2002400086ef153a2ac4383854515590c3617b8be717fe0024000830d0dd22e0c636803307ae17c437783ef18360804311824900b6318440588091cba200422186e5167e3d5c54f8c6f0cd61af21f7cf37060a0c6c637861f0d26191c404883108861b1c2848e908713092402d9064861b0bdc5f38bff0be22e0c2218645001200041c08387186209441c48e71104e0c945e48c1b150e0c343ca43898c8218f460d8bc318dd0bde5f382f707da16cc30e800900020e242218bd704a22a721c4cbff0be200247cf8b4917fe17c400480011cba089c59883ef1f850bde1f685b30c3a2ffc2f880090002106c40588091cba200437483f905ee2d245ae822714ca2cc459b828f20cd0bde5ff86891cba17c4004838907020ab424d8c0f044e00cc5b682f7167d106e5ff85f1083516ce093845b094b0114344800107120e048668e350559102e000830a87f3190403c8e8487df110c2e643ed809e2f8a185c447024e1dfa10bc805178d071630f8646837706ec53b88f90cd61c420ddc66d0cea240c388408f8bea29942d98e5d0b8a3e7a032c7b3044d013e1f686f30dde013c86e81bb011e11bc2388065018a0aac5bd822f100d023e027808f054a0712047c065018a102c0048001161e1184022808f00ce04747d4408f809e00043778e4b1f8612840478b60838b12845cc408f837600243108fa0809f127c03281bb018a002437986f104060aac634846f009e318c3058989011e2c3a027c1bb093e019406282ab18d211bc2508b9d0c8a01942058009018a2c3c230804f038a0a8461882471835071602281bd104106ee0328c39093e128461f82a51721013e0278bdc80c73ad440083d904023b8c31686bf0d86))) (q (q (ReplayFast.packedGroup 6 0x178c2ee85d507c61bbc2d787031d2a0dfc0d986e30b7e0c3210bc19701ce009c00e821713561514299853d1292224c4b6896909b615b446e818f076605d47508d5f0d721bec4bc88078b5e3a522b6c1970a8a252407380e90e1225e206bc49301ae19fa00fc3e107be007a24dc56d01ce126a3fecca51b4a068469947e3893e373218ec24b06391d1e2ad85630b811bde2cd85ba8d7715ec2dd465b8776196a33ec3491d15198e3ff85ba8cb70d247f243f9877a0f5210bc21707f118f61dc8eb08bcf007400a845b013d17166768d87050636f224dc49b1b9212a4683456d81ce126c24f84a11a19065e0cb840b9356085c2054197832e16342c58589002a008c2a4853107da15b415f80e10cc515b62a285dd0baa19740cb85bf0b160ae435d4547885610dc665449b81ce0f846dc8d05094636fa00fc01f188a2d342198c36832f065c2de85490a8a126c29dc97506df0f841ef856d06de38f20cbc5490a8a14f429985dd0baa009c00e85c10b62063c4ba830d0cba1bac37185c504ba0cac0cb4531804e00542a4853d02c514ae29e8166894b1f8c71c4471931a268c4cc88a90c7a23da1f8c98d097225e21f7d12507c222f44c189650bce103469842e585ca43ea174c4711291089e1748bd083fb03ec1f740e7a24e089c07384b7224e14ac0fe88cb224e12944c483f112ea14f42a488a30a560f7c4c99125027e196a1f8c8f10a56009c00e85470a7614c489288a31326063c4cf813f07e1129689385af004e007425246639312264c4518873017604fc67244a5879a19f40fc41fd8b161712073c6f703fa449c00a83e307be008c331852b094a037c07384cf1f291bde0fe85e30baa19fa252c5e30baa19fc37785af0dee162c2df84a51b8d1bde2f185d50cfe0f8c1ef8e3d093212945f6467d8a9210420fed12703fa14ac1134663844e449a0fed127044e449c159801d004621cc33e8663020207f233ec5e30baa00541ef80230b1616fc070867d131107f633181fd0dee23c233ec67d1b622c046e346bb803a00542a48545013e21cc4ba8747098a2622115c22b203d0dbe1f083df0d75089e4d58217844e0f348508227221a089c1e685b7042e009c00e836e8cdb15ec33647f386e6441a186c30d07c20f7c6d88db9084e37123a6c13f1a41089e11385c78e1a2582113c2b90b72089c26b85c70e1a23c42cf82171146258443983c101de42844cf90bd1c4615043fa89930aea16ea113c8f100460074080822701de171c68342278b8e1c344788217004e0074426885f078242840c7886b02ea356210bc2170a9614e42dc83e1044e13446dc874d133d1ed63da8958832f009c00e819707be267c4c988f1131225140bc83e91aa91e561da8179226519161e09090842f085c32287b10a961e5425f89748f6303ec7cd4795842e14e43ca82b90e1a25623cac5430f2a166c2dd87f51c4623c486a87b1119616ec3fb87550fea1f7c71185431326136c0ea893106ae085c2a58631057205b470a85130f6b10344a447b1842e0ae438689348f2b15ec2ba88c08e8f0f841ef8746842f085c3d78795079a16dc2a585b909ae07e40da87b08e8f1d1c66e84270f6710bc66647b190e625d4261840d0e8d1ebe3718d148f2b14e44cf479187c20f7c6dc8db1085232923b8c5651c6d085e011801d0202152c2dc84d70a720f844cf8771042e2e1446e47718a9616e426b854b10e60f8407784c31a361d3620689748e8f0f841ef8dff05ee382a397c33b1aa51cae7d585ba8e23127438746c7a25604fc3a646bf882239a235ec40d0955198e0e586628d77430c59d46a3879a4282340c1411ed119b62dd87d119dd19ae0bb903c8cc71bbc89a44f583aa417c27a465b87d234ba329c6a71a7119263538d8e8c8b178c2ea83e307be164c06a8499207219fa321c0ef1a1518fe0b98d208c7b16a40e184db18a62f4230fc3a30c3d18ee2c990968c630b241e38f0e8c53368c64f842f1b4d0d661d18359057e423c1bd82bd229d187e164834905f91856164834907760c922fdc3bf2101084e1ae821305fd179e4bf813f1131173633a8de08b8f130c43945c58bc617541f183df0922124c149867e8b670f1c68141d3827e074a295c1c90b1a07f2252c9890cea246a24dc01d002a027c15f80a288e3253c1f48954882b155c70b440b8bc617742ea85e70c910fe638389b287e305d469043ef8792389a1f6c58d11950d1e2c590b4865b07242a288b6861b0f841ef830d1b5e10ac6d9430d884a10c46dd42f7886a335217ac3c903f10aae3ab87d709e5089e25d8988842f130c42b41fd8dde16bc71e41c7886a17d43a341c595de10c43d9414d828204f451840c5950228ac09f89f281270414044408f80ae042421b808a80c70164018819f0496023202fc4ef14ca0b6c3d8404f874e053201cc5fb044d00262508d10800b04b475c4001800200147e38379070e0024027844f0cb50026027800500721bcc1ef86f10c2e3b2c0008fc705ea014c869800918d21bd46364009800a113c73f846d00a6434c02f90e7007218fc000861b1f8a09fc00480631bae17c41f740638012001422786ef0d75017e00290e7007218d45f540398dca00040028fc705ea1bac5f58039089e017c0e38b8b0dea2d7202fc001000a3f1c17a86e50dd62fac01c844f103e0024031805f1831) (ReplayFast.packedGroup 6 0x1b7e575870d0dbe2be23c8c3c91e9512ce2d084c1081a12ca36fcaeb0a662bdc52f81a3147a152429e8a0d17a22bd43af8755225903ee1e480fb03e9068e36f8af903461cc63868aea8d9f1b3c3478d168e5b0f2400a46df8a92283439889d50a8a2bc404181a315d614f457a853315ee1c2457d85af0dbe297c1e681f90e061cb23a6c57d07d211f2398c549141a417455b81a315d625043848afb0a6614f42d78af715ea15bc36f8af314be19d4734839b0e622b2a0d1c74d14be0e9c15c89d5077a0f5419887ad0b1a385c09d879115f60ee42d590910a660d845068af7151605d404081a28f230e9c3c847ad8f5a2bcc1de89d50e9a297c57c8707098e2bec32290a1141a2bdc0c8817522411eb672d80b3077a27543a68a5f01de1eb457c870709862bec088864521421ce4506913f15ed1eb670f8ab7074e0ef41ea874d14be0ad454590910a660d6c5068af703222b2c0b28175041a353a3c8c3d50dca1b123a6c3a712821bec57c870715f617ec14646fb874e163481886fb1c2d1cce3838afa8e630eac2c69031219e17c47cd472d8846103487b8ca28e0744440088f008df73e3c2f890788cef38ec33b8eb08dbf14cc2a28af715e21b662d28bd102ea136c3b0871d0dab103428946c58b5e401200ac5b11e9600540fc46a9876645240f744f58b02050c27a46a582ea44ca33bc7d70ec11986548870915610d1e16b83468c0718842fa84270c8d17c60558049002917b671385eb86e2078a08bc067022e3ce22f3caad0e1a2a422f1c6d31fb1177601d864b1eea202c0a08fba8bab01cc73645cb9b9a34440848cae8b931bbc1e68e3e8b8f136c2cc85128adf162c26785c08adb167c36285ba8acf17fc1eb8b4f04221a943374015802a38a2027c015009d14ee00a8d188a63005436f44e7802a29821fdc01507f5061e00a8186893700547214239802a08e2249c01521c9120e00a910281fb005407e4471802a3e6220bc0152055102e00a8a1687e3005460a43ef802a1b52165c015196909de00a8276853f00547654293802a17b2014c01500510a2e2198cb88497188c02d85f7049600c41458f570526023419b8fd1203d0a4e2fb8ede8517188c2fb824b106d085614982148017016c80d832c800f39fc234847f090612142368fc504fe3fe47e384ff0a02001c78482cb1d060154035806d00ce36546dc8ced1b7a37046988d571a0a08042fc8035025a02a408380c10e5a1ccc005881b0b9219da003c0071cfe11fc1f78ebf051636e46518dbb086e2a72145c0151ff213fc73f846708d211fc24285610ace3f1c30b82031dda43dc33082cb0bda3a0c20b807303ee04a435589b7139227044e681751ab2322c21b8d5a800f39fc234847f090612142368ff909d63f1413f8fc705aa13fc28080071e120b2c741805500d601b40338d951b7233b46de8dc11a62355c68282010bf200d409680a9020e03043968731001620ac2e586a8800f00547fc850109fe39fc233846908fe120c242856f0ace11b42758fc504fe3f1c16a86170002080c1f7828b1dda3f2487b8661059617b4741861b0c7201cc355829f194e31d46548c7d195a32bc64e8cab0be200d43498006853f0a7c1248dd11a12128c6e2429f9b3a365c2518d00851700046518dbb04a209246d18d95053e0a2a1f7c0151ff213fc73f846708fe120c242856708da13ac7e2827f1f8e0b5430b820307de1b8c6dc8ced1b7a328c6e08dc30cc200b408585f90d2617b430d862f0c6a36fc6ca80078cbe080400386a887df005473f84671f8e185c10186330bda139c20c411f823e38d21f6c34f1d15094e1298fc88617098c18543e38a0206c474443e1a0d6125c20143df808e100a1b7c2af056602821a3c19d13fe27ac0bc8a04842f014410b4037806e1eb4315432d80b63b72186c1231e290ba603581ba842f14040b341ff826638fc1b88e1683671a0c307849281a3005406380d0832f00540668f588237354c64f819b1a5903160a680c481cf05346948d3905b234b206bc0111de9009e00a86d921c9008e1a68fce803f07fc301803f0fd9005600a840a803b1f5c3e340158a92065c00a85c71355005600f801d002a008c2ad85630a8a027c29d4023803e007400a802301ae009c2c4858b0b7e163424d81010a8a14cc2b6809f07de12e43c840d7803e007401185bd0b62040424d4027803e38f42e081c90bce14f41b785450a6225a419690e11125007e205821701ce14f406b80e90366007c29880270b1616fc1f6811b0e120ba208dc423023634ca174c8a9027e266208dc70907e1009e10b80d70b62177200fc0d70b62072c10b853d004e00542c688491c7a0e047a5811b022e007a0d9c0d70b62072c10b853d0846065c2f185d5004e00541ef888d0366163482e88491c7a244406a894f05d21a1433a8c3c836714f40cb89550b62072c299842307c214c4459813f03660ba42c58e3d0f6a2ea20d9c423032e0f841ef87b51a81035e29e8533032e009c00e818f01ae22344ac895511b205d40d985310e9a22ca0d9c19701ae223410b853312b223640ba8027003a063c29e84230bc6175400a83df0b1a4174424891101aa253c17486850cea35d206bc2170a6614f40d984710bba16f42f185d507c60f7c18680d7068d17761b781270b8111c62c5830d8e1211c20d9c0e70bd6)) (q (ReplayFast.packedGroup 6 0x39c2a48013004a0e94080858d0a56385a080c0e7074a04040c6c0250a92004c0b080e720aa175c00d85e90a7a14cc2a286b701c2064c203809f1f1e038c0c68083113d06362a488591096149c4294101857a039e4ae85490bca175c00980250bd2080c073858d125e14f435b81671c2e0eb4080863b0d0a063411583f30cea22040a0891287e722540a0897a8457363416e8dd4831b34dc69c86a7105219d44894101802600942a4853d02ce175c2f486b7125e039c04e884b10c604040a081e70841039e2a485d7002600942f481610a7a1adc073892f031a050409e88be831b006c0128d390d4e08ac2f18671031a24e431f88e2864b21644278863027a194a083c20500360094104818f2286064a080c58d002600942a4853d02ce385c1d68533123224bc437858d1c2e0de42f4802509d207242f280210c7604042d8903a8203238c46f88e70cea0e6a071c203194231f47748cad09de24a2070c013004a059c2eb85e90d6e223c49189670282194a04ec53d02060274070858d004215842a485e50bae004c01281671092385c1d6867f01c616f42488545080d03862c685330392152400980250bd214f42e08167109213a470b8379075a3a642b8409d813a14f42a4867101ce038419283f7020d027604e85c481c308ac4a8409d8a92040c009801b004216bc04e85c10a8a162c04f80e102021aaa073c54907e6226a04ec549013a178c2d7853d0bae17a435b80e70206004c00d86a90996027c30086e50dc62972354c1030cef151426940e7804a004c0b0820310fe23f41b380e6813b177c2eb823d013a151432e4671803600942d886be813b040c2a48013003608f404e8205040614ba300c3cb0e0117161fb895c8a5f41448a58d990482362a293c867109e161c68e83b9076a21d42f1885a84571c244ca418b8d860c42083c4eb0332247c458822b0b021a9c3ab87d71c76255c0c58933020e139e16286ae8317081410483c503161b5c19744218d4e1084273870911e5139e1028d3d0332006c01285e3031a234c6938177061e239c3688d4c88431a9c2bf83b30cee0fdc851899a87ef1c244d743f3910621e444586a7103a1c2444385e311490c9609f8141115d033e2f280210b7a033a182c5a502ea1aa2086c1c30b52043216dc083035508ae45881d512a104362328fee820f041c19b83331115041e441833b123d02de00980250412080c17d82f90d66058a04dc103040a004c00d82090406008418280b7020e08f41f983f70d4217141e183250136139c17f80df035a339c674809f0c02108c1388cf10c4608aa04dc92f0b8a0fdc1f98107016e040c10182d50f02026c3d4810d040a004c01282090a5e059c2108371064e149c192410d816e0fdc012801b0b8a041c3c0809b0ce2063c1e2816d00f6081410388452312150415680eb021a1cf43a782db0d4e226a16dc1a505b606a23d4cce705b233aa3c0c5c50206004c780867187e608141048ee08b8b0fcc0838203040a09cc10483c30dc60c9a1fbc3c307ed1086009802101be3ecc07143f787ee08141f982090dc20c9a1fbc02100260fcc00d8103016e33d406f84e71b56080c6c78bf717ea081c10483c3071a076469c82d7125d0fce1aa81079216041c05b8103040a004c104820300420fcc06f80e30392164c16083bb074e3e241928e47083644645eb43f3840a080c6738ce9047e33aa083c10306a60b0205bc919017a02dc083810307e617942eb82030cfe0b041aa87a887e70ad441283a7104d02de48c8331020e081410483050f020f0c1938325105e080c05b80b30206004c00d83f3013e3d3c2e283f70506326c44f808312e10fde1988205040636346cd8ca91dc61dd473d8fe91baa1b9c52e8dcf085e23fa1f9c2071056082410183f707e60e321fbcbcd05062fb21f9c423017202f40598205040620c4463883307ee10842e28837050636046c28faf0ce21eac1f94837840a080c6c68d9b1b6a3ebc3d58fea9067004c0128593109120c645c889507560e9c4938341129520be2f285d70cfd20ae2f285d704062f3c33f828317dd209e0598825184e24123c0c0b9118e041c3c080b31e32422c19882050412311c0cc80b7017a040c00d820300420c143c98829104e326c082810119fd20a649386a712f5209e10282090b2619440f181ad06e20c923c0c0b32116175c2f48f190d6e17941018d8f050619fc6ea4107820e1e02324c20d0c911e0648c81030f0220a411e82050026006c1048203104d1e0648c8781105308f4081882906a20b02414c0bd047a040c009801b013a20a41dd83d31056020459e8b3b1c8d20ae059881f1cb62252414c103047a0b02413cd83188e0272083c23d02060814009801b0412080c1989119013a311c11e81030026006c1018205223202840598021104e08f408180130036080c10291190142008411f824d1b3211746cb810702023402413cd81048e362c22e8d8902023dda3c0c23d0166040c10280130036080c01088ed1b06028422e81010f01209647d80b91159207e43c80b911010c46162831089630ccc258481d866645ba40dc0fd1f35206625f89d8902b08cc745480f898626f2406c80d192a35a40d08d24901b2034641819f1a7d20360ce819b19891fb68a386ca869b095c79242fd85920d3417e47b58afe1c3a3d6c5b10add) (ReplayFast.packedGroup 6 0x9546e180711a2200d61518120800f00146cf8259006a32bc0178dd3049e001a01ac04708aa0ba2003c0070dd2376a003c0051b3e09640178dd31a762e5c3b38749000e00d46578047055100d62118259085e370c3f38f371d2243246b140079a762e5c73d880b005e3ec46e94005805e374c69d8201000e36441218035000a32bc02d86e91bb643045cb40059a7600ec02384551e0a09b47b381bd1e12028c18689011bb634446b1805519ee2e5c0548004806b001c6c8802f1ba600d4657804704da0aa201ac423005e374c121805b085e10dc6e18dcd006a013467b90c11a762e5c1078056806b2fec5fe843b1bae00d413f828319ee20ec24581250b9e40348b38e9909f6148420f4035805e374c1218d3b007643043f74007805e374c69d8bfb17fa014c30b82611f86088c67b827f006a09942118ff91cfe13ec23682a9195e09242178dc3000e14842ea8d1121ee04140548d6320b61c9c06042a9884606f4051848900da37342158dc284cb014c130802f1ba609941248caf08aa3d9c0de80a309123444137c06d0141099602982610a0a376c0178dd304ca32bc22a8a9c84cb17cc02d8ec484bb188c30e8d9f045b0a8c6ec414584a23e4c345411780123732049c24d105902263ae8d9e80af376c5c68dd680631d746e1402f8062344469d80931b9a00bc657841d028900be2298d3b006234440498dcd005e12846e18f6d0dce375c37a8dda805f04240178057047a09bc12e8dad1b3e045c0448fdd1ac63bdc0a2c4a11b85024e2298d111fe21bac67b8dad006a08b46578117028a08f4132825d1b220b5c04941458c120512116c4530c1209c475e85430911024e6cf8d1100ae3fc467b80930e4a1c8c73d88010422170c11641459e9a3c9c6ec84a91b8504862548dd88143370c2508dcc806334ec050806f00ce01c46b18caf1b3e066c096802f00623644006826521760b547e5827f1ff6375c2298f111ff239fc2fe8ddb09d611b46ec85f9028a3cbc40b8742814302846c8805308a63fe427f8ddb04ca3fec085c6f51bad028669d80a10542367a050c0a1195e09040908dc3087e392481184450a1237646e686270216046467b84731bae3db41378dad1dde06b62928d62824302846578241035a37347f88cf70242375c862820e824311440908e80835b127c1528dd880630284657824100621824006806f1ac6114c78b8f11080e34ec6ed84eb033604b43a2410b8016374c0508caf0482042c1378dad035a108c2168dc31c92408c78b85250a12376469d82a91ac506b60058dd3014232bc085826f1b5a045c120803100b6023439287231cf63fa46ed81ad1a763e1421f8faf1b8506b60058dd3021609bc6d680a1195e00c402d8241022e02343928e7b05ae08442e18e2c822f068478b8d3a8217002c6e984530016374c0508caf0482045c3048bfb17fa272447f810b19ee0134055848f080e1014014848509ca15c438a8e491b863ebc3b38f1709fe34ec5cb8dda822f108c2168dc32046392477b8f170dd637642848d631a760aa46d640a180ce04741388fb88017002c67b804d02320e246578067035a108c050826d1e0a3c0408b882b1b5906b60338119009a090c31185f70c96202c4048e7b10023ebc6e184410142027c1368dad1d563f540d643898bee10dc1c4400b905e32bc21b810b001520be033811d08aa011c050826d1b5a3c147808f391057376c6b188351a7506b669d81ad1ac520a63758dac904f3fa4412471b8e3620963738dda903f0944657481d854620566ec844b08b61f8c6e144a389463442402c24d1b211f6e01b831d19ee1eae2f88d3a8f53160c23285548bd7003473640ad815a120474d41f783ee07d42ab85ea890f1014203848708fe13dc2b8476b802200340c9431786320c5c09c45fd8c5e43c2239c4730bfa083c3b5908c8d5f01843574239869e08e205bc0b701c117262db85c884a7000412945fb874617ea3c0c25110090bde21882f68837010c20d467d877619f2318c34f0c6119e60d18a3c84f319e413c4447888e3d8a2cad11f0b291c6602d901a8d7f168442146af848e2d6211cc3c3047114c61d5853085d70e3c17546a98b421c621b4c0bd06d1102e1a7840a84ab000412a46858b6e1f6a338d04f159119261da90d68c7f0f04850452b859e05fc7704207840e082437783c10719149e0308fe31bb23c0c6e844f58766463c86a42e386660b1417144919c8a367a23bc8c7216224621f9c4e92075058e27b83e4826b1a9c08040e787ee0f3c07380b78b5e15240b18135016d058e00980250406152429e816307e502de05b8013004a0824101853d0dd243e2210c3010dd20be21f9c6e50dc20bfa1a5c34b10290c961d8847721a108ae2cf8ea4831b05b428941618dca34520a6c4311fb5040626d84f481c717942ef85d70bd2104a070c0e70a92004c01280e10b1a14ac7c440e181ce06342a282bf020215242eb85e9040614f435b80e11106220444d864910fd0386012801302c2175c2f486b7029a03842eb80130036108c04380a3080e038a0a6c5d70bd21adc48488fd029a194a0c6c10101ce15242eb8013003600942f4818d074e058429e85450d6e027c070840701c608ac04183248457004c01080df004a0584441884b10f2207c8bf889a831b152400980250a7a06340b390628203))))) (q (q (q (ReplayFast.packedGroup 6 0x370c0058dd3000e00146db80330bea07143018cf71016014c72e8fa51bad018e0058dd304a236b4003824f1b2209246cf823d000a36dc2fa8bfb17fa08ec14a81c519ed00de03180371b8602240028db7007632bc019800b1ba6202c4088e5d0e522cfc236809119ee024c6e68fa5011e375c68890231bb21874050c0051b6e002c6e985f5008608bc10a87f11b2201242ee8d3a8127024467b800b1ba600146db803b195e00cc4058e5d167e11b409284d28123002c6e980051b6e00ec65780331016397459f846d10221ca401b8dc315de3d546e68d11060619046cf805b1e46022a01bc0051b6e00ec65780330016374c02e90b91016204472e8729167e022c236810309fa00da044cdad007632bc0028db70016374c03188110e521e046b18bf9038e43dc6e14063800a36dc0058dd30bea3b943268dc300bf002c6e986230111014e0058dd3047a093c14b8d908087016c02c8d9f0fce358a003c00b000d00ee0058dd30076367c0218dc300a6364412d862100d63d1469d805f012636b202fc03b1b3e096c0218dc3037a3d9c244811680a74334022883900a5010e044803b8016374c01d8d91008a010c11e82471b5a017c6e1806d0375017e0058dd30086091c6d68f151ece014e0938116808700ec6c88043062a375a021c03b1b22002c6e98623000a36dc2fa864b1016397401c8cf70086370c13181230efd010e0028db70016374c31185f5174e192a01dc00b1ba6090c021880b0075010e0028db7007e002c6e982431cba39ec59f87ef08da09fc02186831bad010e0058dd3048600146db85f5007e39ec10887ef1cba300c59f8623040201ec1eb8fa50cde11d42b38dcd09ba0b1c34a81270e8204544ec403b800a2d046db403789a63732018c1b50e05002e01b8caf0076017c69d8043001606dc4108d1100623d0c244826e806300dc657805f1a76010c00581b71042344422e844d0141002e0298d910016367c6d6823f006e32bc02f8d3b008600c401d845f1df23f846b1405f8016367c0298d91006200146db86eb1b5a08fc38d40538dd600dc6578fd71ac6014c69d812d000a36dc01e80311b5a067402f882480a700dc6578fd71ac6117c13580310076002c6cf8269037236b419580a50612282c5438345057a2b92018c031007700dc1388cae8063108c01b8caf0076364402280311b8601b43198a71014500c601b8caf00763644022860b084600146db84251b9a3d3408f803080771bac6d68423006e32bc0058d9f000a36dc105823f0076370c2128dcd0dce12241fa8ddb05fe150c69d82d91e7900ee0028db7007e002c6cf823f006e32bc0368ef71e8a1b9c6b18d3b1bb6067409684ef0e8900de414800b1b3e016c0028db700662fe412280371b22014c01d87750ef6397439487bb011a06640d0819f1a76358c0978ef70a06370c6ed862d0bfe168475b8f1f08ca15f427684a480a700dc6c880051b6e108c2148dc30c6643c201dc03b1b86014c77b8d6280a7002c6cf824500b608a201dc00b1b3e091481340378016367c122805b000a36dc019803b063a34ec02987250e46397473d8b4f1fd209fc01b8dcd1bb6181c13f80051b6e3fac23688010016367c03180911bae00e467b812522ce39d48138dc280c7367c7f18dd8806f00146db8feb08da002c6cf805b006600dc1458cf71bae012479f82151bb23b2468840538016367c02d80051b6e00ec18e8d3b048a0cc4019807b00c602340458d630332040c0978ef71b86014c6e685cb0fb6004c0838c070a121ee43164053800a36dc22c88270ede39f43b68fea8077002c6cf8245000a36dc01984291b863bdc6b186e7033e0c243c98dda80630484688400b8542344400580350061002e00584491b85002e1508459022d00266e680091b85001601d800508aa32ba002c00500163c5c6e9400b8016014c6cf400b8e3200ec211807b01823644196844f1b9a002c2e540c18182001430b82610ee50306124803b084600146d6824b1b22080c08580c119ee0a3c28f90b71bb617cc3578d630be2051424581250812413c07241459a223734250843d1b85042e311803b084600143918729100220443db8f6f1ac6376c0978c05216e387c0b440c180b6108c315844f1b99014e11680531b8600ec22787e280a710f401dc0051f0a376c028850120d6042a017c6170ee500160178dd3000a36b4060803b047a09441268247195e36446cf80470c2e088c035836e8077014c6e180c10076358c10780051b5a00bc6e98d3b028a376c2ae8835195e367c02382a306d6376409387e2828b03040298dc3000a36b40178dd31a763c1427f8caf1ff210bc34587691b2103060298dc3000a36b40178dd31a76108c22a8145195d00ee0028dad005e374c10780c1100a00ea107c02f1ba617dc2f98d91165a376a01dc0531b8600146d6802f1ba634ec0608d911d561dbc394803b1bb63c14657842f0d1500ee0028dad005e374c69d80c11b223aac73d880b00a6370c01d855d1ede32bc21580471e02049c6e640c180a6370c0028dad005e374c69d855d195e098c7844053800a36b40178dd31a762fec21e80531b22094c7fc8d9f09fe376c41a8057a1ee358a029c03b000a36b40178dd31a7617dc755824d1f7d00ee017800784ba374a002c02f1ba609745fd80051b3e001c6c8805304a6) (q (ReplayFast.packedGroup 6 0x2b427c41b98a7a2642068c3b90b5607041ee83db0aaa03443ad81731ef624f48b2892a836f168c07e41b58afa11e400e84f2830f119c01c40b7816e257a07ec3dd07b203f20c1cf9b20461a1206fc0b30ca102de2a480df016e061a08ac5a5021705e486a8e9f0a2502de450810b0a66267405b88ee821703840c184cf130d037e2a488710a8a25cc45080df11de14cc29e899d021616c404184c10b4204540da80b306e240c206fc54512e60ecc26080de829b1f040a641b587ba0f641ed814d0f7a397c3ef84ad2216144a0d6c4191cda173c006840480130eb470e80c91c2e036400440df81de037a0c1c1830e1226c20cbc093201d060e0c18549030f14f408541838b1a16bc377853308da267483f8549114202dc47780e9079a05a6789859503063a6a0a6c3d707b2020c21c410b821623220a2cfd309e5042e450810b132104561eb83d9022a10e43df873c816f169405b8e9f17a104862f58402823f1ae41cb411782ee0baa085c3d707ba041e2c0813f055644b207ec0930fc2144a073c7d509e5038e47a808b119903862d8858d0b81037e1ec83db0b5239ac0f840cf8b4a070c1ee83db0f6a033a068c1c307ba0f6c2aa876503dd033e3f080b6818341343f540b787ba0f640ba8512814708cc1aa83c321260ab2050c31b05461c1204ec7ff0ce5026e7bd91150621024e1ed83dd0e1d02460448375016101962d8806503f1023e0e481ff0ae10026004872c802b002400a408d8012206a045c0090df50226004819680f3002406840278012009a027c009009d01c6004853a80070024001406d801214c2032c009030d018e004849a80c3002411c405f8012124a02ec0090905015e00480fc80a70024205404b80120fc2021c00907dd00fe0048fac807b0024165403980120a4a014c009005100de0308f1a806b07740ef83710067155c0fc402b8b1a3d02010c6751bad006e65b801b1bda0904670401b849e090c65f40138756199a004c0210026177c2eb82050036082410185c5057e00ac2a280e1001219741d182f912163d1434e4025871e13d2010c013057200942f480210b5e1804368853d09d200cc37780130b7e02dc0e480ce806716bc2e0858d016d00ae01a80e2804317942ef85d70bd2104c386895c8027004c1ca839f12ba0ac448c401390de004c4d3802112ba039c2c6802b1c2e04ec4ae809d2132227c01989410bc60fda019c3b106760f443d0874f05b615144b8402b81ce0eac07040218026269c01083a301c1008600989a7077a00241ea40138e1a2574009802b0069004e386895d00660ac4463886f0026008406f891901722d9c10380358e0e26ba019c8c703821c344ae886f0bca175c1028013040600841e983a3074a24bc33f80df0136246423b894101721d4c1628cf319ce33ac6748281060e1e5a015c1c9074e081a011c6e105f5002e1f2857080130d6c070400786420c7c1c64005800a36dc0058dd3000e108c2138431086a370c6e68caf00121d7418584908013002c6e980051b6e001c2138dc30846017c2fa88130016374c0028db7000e10d465784311b9a109c6e180091b220114223806d084600ac2928d630a4e367c32090cd04ae0d34051802305663f02015c00b1ba600146db8007086a32bc2138dc308463e0a004c0091b5a001c21180051b6e002c6e984311b9a109c6e1805f086a32bc036875d024e367c79c8d3b1d561d9c4008fd500ad00260058dd3000a36dc0038435195e10c46e684231005001e0058dd300123e4c0058005005600dc01e84611b9a36dc65780330012374c0478d1100e6001c02d8d9f0c8200e2003c00b006e0014015803d08c232bc0038dad1b6e374c3c08d630a4a00cc0048dcd011e3444046862b0332068467b81070f55001e0058037000a00ac01e84611b9a36dc65780330012374c0038043006a202c4088e5d0e522cfc3bb8aef011611b46eb8cf70142172a01ec0051b6e00240058dd30bea00f46e186211caa00ac657803d1b86017400480051b6e00cc01f808b0016374c01b877d167d00fe0058dd3007a370c31080051b6e0024805403d888600da01dc41503f100e602c81ad1cc100d6004800b0c9e374a015c009000a36dc0058dd30bea00d46eb80391b9a11bc003864b029a3cec404802b007a00fc67b88011a763644091828f04c63f0420d82f31ac636b43db81b91f7a367a01ac037006a00ec6ec80370896370c25082a51a2100ee0028db7062a3644004800b1ba6187401c8dcd1e7633dc77884a28073116c01b40098012375c01c803b195d00e601c8d9f047a002c6e98bfb17fa09441278dad00c6364201dc0091bae00dc01d88148073002c01c8dd28077002c6e982a31b3e00e61248243195e0c546c8403588b63732004c0370016374c01a8d9f0492090c1238caf1b2236b402281bd0896116c4108008806b00dc0028db70016374c2fa8039006a001c6c8824f195e01ac0de882308b633dc0e28dcc806b00dc01c80051b6e002c6e985f517f600d41518dd90c3a0954025806519ed00e60058dd31b5a207440f403580e201e468880351b8500de0028db70016374c2fa8bfb17fa00ec6578033006e08f41288249049e36b46cf8d91000e014c6e680631bae191c4058e5d167e00e42368cf700960a3c092916704a9018e308829104420bc4737405380c6) (ReplayFast.packedGroup 6 0x41d406a8e310c760cd40a38091030207ce47585a1131e24b40e180c0830307cc07bc70d11ad02460f1837101e607d42f681810122018a079c0f701e5013e857804f01e703cc01441f38b32071e0e1870d038d06fe00e8543037e07cc10188551f6e1c340c6828d10b9080e0df81f30b26080c47283350e1a254c7c48e59028e032c03181c4840706fc2cc85931f6e0cd438681ff8af20f5c1ec81ff01821a9c5ec8bdf17e6184c80a41ff87ae0f744908f89027613cc2618dca83e707cc0df410b87ba0f6408541f3838616642c9857901fa05e47db870d038e0e9c7908f89127604ec06741c792a6030449041bf80f606fc43641c58792015c0fa41bf80f60212060c3d707ba0f6c2bf86a70181051626185ba819f0f5c1ee83db0aea051200ec01d1141013e07b90a8803b232406880cf003a05d4027870d02da235c789870712c501ce01988e4809f05b40ba83d707b223bc1df81f51e2607e42ab8f89036e013c03985011b5d06de3838996831b1c1c43b40cf81a2063446480cf11de06e438389b0831b0344067870d0b320f5c1ec88d70af21c1c07e896317be2f6421e818282b319d423e40cf8b32070c2bc80fc81231584048401d80f6033c0db81f3118a23ac0e2801d031a21b200ec07b038e26142bf801d0aae156c0ac892d073619d43848915057a256a0acc4eb08120f5c1ee83ab02b23b5c0df87d309e604ec18081dd06f60e0c061911f07f506fe28481be803b15fc03d83d707ba0f6c81c89150cea0e6c49683ab219e078c09d80b309e6007423e41c780f6063443690750e12256a0c6c57f09d6142403d83d707ba063405a81c7125a1f4c0a084f2838b071428484eb00f60f5c1ec8daf1942112c2a641c5836e15fc2758509031a168c1eb83dd038e03f43e981c483e71c1c0db41c5833613ca0dfc1c7031b01ec1eb83d917be06345ec4033877e00cc7c441b98bf60a320dbc0cf13620534477418d887a15320a6c0e90d12345435c83dd07b20f6c2d085110fca1c7c51084b481a301ec4d440b782da3c4a03dc0b70a6601ec0c680d11342230c071c6c50782065a068c18d00f6034405b81b90a8a0f641ed814d12ee2334071858d20663e241d380b3027606d44c5866710ee03bc0f98c09128e05d479088a6836b0f5c1ee83db03690536068814d016d065e3729076831b063403d8533134206dc0dc858107ae0f740738196836f02dc0dc8533027e050c44e90951255065e0cb818d0a6602dc03d89a11d461a2406887cf07b20f6c25785a901d63e6c4744197831a14cc05b807b13423a8c34481c101a206e41ee83d907b61ed43e784aa831b01ec0c685a5032e06dc0df8175114d06fe05b807b031a065c2d281b702f2251c1dd816d037216040e083511e420dcc1058328836f06e42c081c101f9065e2d281b90b02070410780b6831b01ec06880b7031a034405b81b907b20f6c83c81f11f1d063647a814d9d4607fc362407b816e06e41eb83dd0406168c0a681c10b02071c3e9807b036e065c27984f102da1b0c09d81430d423e3c46a861f11a101ee10185a3037205342c081c101261d7c0e38753016e15141dc8eb100f6224486a81d5126e41ec492407b829a0ee410185a3037216040e080930ebe3ac40e387d30f7a074406880b707ae0f741ec8439036e065c279807b02da05e435c813b04120d8c0df414d8406168c1028215029a06340f38549038906362a288b5016e0f6c455818d20f21eb43f280eb10a21c7c354414d842a162c10282030b46034405b81b90a8a0f5c1ee808b1f1241d409d822111b6215410384f310fa05343ec4221816e08542c58f890276081410181b907ae0f740e181c70fa613ca10ac2050406168c05b81b9042a22ec2c6808b040e23840678896842b081410185a3016e06e41eb83dd0442070c10a87c30f8e1f7c3eb818d0b1a41c47c4418d816e0f741ec88ab031a3e3a10ac0d1016e0f5c1ed82148443081410180d1016e0f5c1ed81c70f86085623c80b320662322102c57f0371080e299899c81a306e42bf84b70a661514068896b040625dc10a85330a8a25ac2d1858d116a152410242038a661514068896b096e02dc3628f410d72163445a81c10b42065a068c4b704063d044d884b7040617042d8821501a1081e05b81b907ae0f741ec8f89074e04ec7908206842b17042d88597016e06e41eb83dd07b2152410281c51f120e9c09d9055040f13cc3e987df038e14440e186c311a90716455887b03860712102c0b703720704102819701fa0eec1a990550d7205b4837420587ae0f741ed81c10fd6065c3eb86c309e604fc44440d1816e14cc47484c1097221a44c09075118603441034203840a080a104c0b7037221ec44481430cb62212101c58d0b16080c05b82090b4212e44c5820f8d8a082e35c8196841314cc25c8980840b16342c582030b4e02dc0dc853307ae0f741ed87eb0fae13cc102816d1f1e082446188ab0a9205d443d420983720f741eb83db0fd61f5c27886a109e604ec05b813f028608240cb86c30a92221430f8888841314cc103c549113908160dc8533036e230c2a4813f1139080e0e084b9117507fe34486b9037907c60b680eb1811071e1ee83db0b461e620e2c17501f906f61ee83d907b6168425590ab0a21065e1ee83d9032d06ee2de858d1f1240cc0e486ef1d46))) (q (q (ReplayFast.packedGroup 6 0x30e51180c3019a277c06e810f01be29bc2a283b321f603bc58987630e7e055206fc01f0792409456086d30a8a2bdc589833b076213047d3879f0f461d5439f90d1149616c40fd87911e26064c075812f01be0442087c0dd0186277c066801f16362b042f1869f15ee1f2c19d87a722ed037606180cd021e007c13a89df072a1bbc2d783cb204a426c2a285e30c6e1b243468b1315ee00e4041833b0cf6037452586c70a7a2c8206ec1c9075a0374143838d02620a62087c0c3019a043c00f89df0b5e426c58d8a6f0d1203bc2d48465097a0ecc82b90fa821f0334061801f00120f242d889df204a426c5258b1b0bc61b2402f858704fa02ec23284bd15ee1b8c3ac87570f921e147f384790cd21bd41f38619021e2b7a004c58d001105560418be4803f1c24594401d803a007a0a6c01d0e2d052600e8712821f04f417140c39446030c0878b08828b3d940c7410f819a0514525854513be043c0a48a6f16522c4c1dc85ab01de020c2608efa8293277c53785af20fe2c4c57b85a901de020c260912e821f162c2d8907901d614f415885c1096e132c5908b1315823f7c04180b9021d051652580cd1636277c61187590e7e0ad455582b115820da42a28b12822704f409f8ada821f1cec087410b8106466207ec13f1ac903ce70c8c2a818703cc58480cd208e04ec06183a713be0ef4537907706620ad482a8b291556068c04082de81f7269472040f7a01a3a7477f40f3819a022c58440db8b0e3dea066cb270e1a0334584405780ae455a067c70d1611033659380cd01a606e44ef82b1098615e45258ac10b36378c86840cd93be02143868b09164e29bc0698a2313be0ad42bc80cf06a60332069c707165103461e09080819f167c5558081098603bc897811315ee1ce474786d31c460a8c83481ec819b2bdc1da8173098615b2065c1730ad9030e82390330b1a072437785af1d461b147a080ad0376421c2b840c187921e440fc817d00ad02de2c690311c2e0124055c3c500ca02ac7a5409386ca3a9203dc6130801013e36b865a803b034438389b1003a01ec068895f0c7e26742cc804f0d72024c47780b70185024e068859907ba0f64060404f81a201ec4af863f133a166400e8d15021623ba00ec07b003a03442bd81c107ba0f6c1d089430da641fc74781950ac2165c344879901261d4c3e781d70166257c02784bb096e261c1588f730366393a061c01d0b0e07041ee83d907b6364a060c17921aa3a7c28c40918196036c014401d803a1c1c06840358afe13ca00ec01d136200d403dc70d01a1013e1ec83db0b3612aa01ac99d0c7e257a00ec8c9003a024401a804e80e71fdc0a2404f809e0344039870d10b901ce069870d129a131c03981c311ae1c1c06789630d7203a434481bc80e716640498f30809f013c069807b07ae0f6c17680b300e621b44c280c1097a11e2060c07b205a263c1eb83dd0f8e1f5c27886a10d4e33f44964073809e0bb481680d300e6030406980cd098616641ee83db01e6030c47040f39f12155c1ec83db00660efc0f88e26819b166417680b307ae0f741ec83db098e11e43e187c70fbe1e643eb85c7038613c40b686a10d4e00cc67e88d080e7166405983d707ba0f641ed886512fa131c23c87c30fbe1e6428981c302da01ca027c0d307ae0f741ed813b02a205540a980f3019a013c05981db01ee166407d897d098e11e43e18799038623940dc81b681f703dc2cc83cf03fd03de03d898f130a12f40da40f382a6055403d80f312b61c244d6814d03e503ce0aa81530276034c2cc81c7037e0f5c1ee83d909e61f4c3ef81eb0d72033e386870711ae34544b1404f82a6055409d807b019a013c4c2897d0b32033c38381c313160a3447040cd80f621b4060c6450319013e03d80851cb2155c06983dd07b61664263804f0182030e0e1872a81831c1c0fb404f877e06c40fc40358122007401a902d1cc6078478c837306e20334061804f0182034e03d85790b062612060c0b300f60f5c1ee83db0182261447589150386169433a87990f8611f2060c0b307ba0f6c2cc820503861c343cc87c301f9013e0a480f300c607d201ac01d0122030401a85730a9e15442bc8e31030100d601a814702a204ec1eb83dd07b603ec27987d30fb21f743ef87c90e42013c05980d301ee23840ac88ce809f054c0a38151027601ec10188eb125a013c0ee86a7127e06bc171875112b5080e0a3815107b2171c0b681dd0e1a1c1c46b81f78c8a23d20eec0f303ed03ee03d898f11ca03cc7cd81b6806b01ec01a898f11ca03ec17681bf8e1a254a07dc0cd018606fc102403580f600d44c288eb01ee01ec1eb83dd2116077449683ad0d4e2454278884720e500d6101803481ef033406180fa806b16641ee83d9040a422c10387e10a2605b401a80f6840f0f5c1ee87d509e21a9c3868920840b033406180f701f7018c07d420387ae0f741ec83db1f120bb42ab80b3019a030c06981bf119e238433a847d0f861f7c0f587070d72401447a41bf80c600ca060c091003a16940e1807b07ae0f741ed80c11c62054c8458f490ae602cc06687990f860d6407e870d122a05644c240fd87ae0f6c4878159129903062d281c3030215e40e380fd074e05e40df80c120aa24720dfc3a71e4224ea0c0c07b131e03044964091803a01ec2c981bf1e52) (ReplayFast.packedGroup 6 0x2a0a04cc099099a04a2025c5d90d1e012a086cb1d021a1be40b5410d96160acc59591590d0602ec56183910b061ec4539818915f20adc5568339214609645938a4d021a0d7c57082e1058a39343539174821b16a42328aad038609745708ed321162c8c05984db021a152c12190ec831302ec34191590f6229cc1ab82b704b22ab4526818915c2097612e84b90a9643b20c4c2c9031109660e1825884bb0cfc6fd854b09a104362be84db021909662c2868322b22cac1e58ac314e640d41d984650b521d4c7118799214207bc59390d50a1a1b7c3698dd684871fa43e4874c845b168484f41698bc605a20a1c5a108ca12e435e4043878608cc1aa80432315039607283391cf103964fa833f13fd037e19c83d081130eac867814b0112078a05ec9e7141e050c50040bb944a287406f82b10d0627f433a82b9137a02f411689f1017616341d390f50c8502ee0728cf3048602f405d89e4848726d405f89b8845b022c89d40df8372289450880df13e2178c0b489e9143a41044de827d0eb61a8c51185e302d227a450e81c10b421ea426d904281bf287406f868313fa19d42f1853303ce28341168a2281bf178c50683b1143a0acc06f89bc845b06440bc8d5c82d303a4351858d02d106e651381af8e122842066c0cd03d600841168af3021606e4534822b1c461fd42cf8243035e094e2bc85ba84870ae4085422d8042042c83e80cc82d316dc1e686ef02d1085626d87110b8d033601080cd02171c3457f409d813a16ea066c1eb01a200842dc810b057203342cc81af15b219b452242078686081a104c337040f09747bd41f786921b4c84941eb8042090a069c3b904a500863868020815f0d041c783d080670cec3354021804200cc0f581f30216033c0698ab90cea07442dc816b221a19e40bb8d150d72166407485b70dde072c2bb85bb0fea1fdc3ef87c51c721454581855309b2164423d8571016602bc2f641eb806615dc08580cf0b3229040698ab9206a1d543fb81f681a7008401985b902d6345435c80e90d12042c06785990aee0acc0de8f9b1e26131c2dd80eb02da027665e87f480670084085809d03721d4419883bf0aee034c25d836106a616642dd81a300661fe40bb874f034e04ec7c482ed0aae046471340338ea20cc42bb84bb02b2071c2dd80810ff21d3c019409d813a008408582b1040e12ec2cc85770b761fd472f81eb01d1081e52585cd1581027601084bb0216034c2cc825b013a17ec130409d84b6042c06985990aee0af40ac82bb098e16ec05d809d038d07de0f985ba80430964010820714c6042c06781750aee07dc57583b503e615b2103c10b040e29bc15886830562295c33a810b20fa06440d181771ab9081e25d82b10b3e0e9c2bb85bb20aa08220fbc6d31d1e07dc002402184b2008453182071482173455c42078216096401080cf02ea15dc52081f30b3e1bbc2b6866d076a2b44575877120fd00861588683021608b42cc8577004208541034021845a12ec01041f78d1207da010c5770b3216ec10486d31d1e1a24068859904c228cc0fb802084c315dc2dd87f70eaa19b481a8ab4845b29bc130822d0976167c2bb8de284c30af4061425d827a451a12cc10b0b3a096425d85b902d615dc2dd87fb0e7e0ad40e3825d0572056212ed017047d096e3838a4e84b316e4158816a83ef070c2cc857708ca12ec2dd87f51cbe07da12bc1770d8638e212ac78f1c71094e36186a4849b1a9c8cb41ed83da06aa0f5c68903d5092e18b80888227044c51b8141148d08b65259035158106ae0bb822c806706ac0d4813b02da00ca0fbc4ab0a161e62085c10b214607dc0858aff021618fc121c707163d08b6040833d0351042e116810b0b6a07f40d7422d8b72042c11682418d4605aa116c63f0b72042c2da81fd09aa06ec341823f0cea371a085d0a302aa428c0c090a3045a167c0dd823f017a131c2bb810b0a6e077211fc707158908b61168158847719d452b4239846609ca117c3c31d9d08b68518229857206da07cc0f501f200a2111c2b914c508862cf868084131fd43fb8e230eaa3a9410442158976378a107c65b014d042e331810a84170ca41b983d4841319e481a8ab6840f295c81a8a2883d728840f540a1879602820f5c4bb03d508162618818837f0e640df41af898606ba032c3c500c9062e1db818a82d706dc0b542038376030a068c3a301a107fe1e1834a831705dc0c540c5833203120fbc70b163d07d609e8d6483e712ec57f41f1827e2b320ddc2b10375036606c86ec82cf0b4c0b341ed8e9e1fe42dd41eb8b3641620e9c57b03a507862ab8f0c83bb1c1c58b41db8e0e2c920ebc19f18f9071e3838ab0837f0b1409e9190837b1c344eb41b78e1a06da0ddc70d214606de3838b0c836b29045818fdf142106ce19984e6835f12ec4ed4151875a00a4064815103c902be33280af08d5063666e82f70f6637fa06cc5cf0d6d032606480d883031c1c53a416784ee0e320acc70713c505563838a26826f006400681668097012c68b40d981b200a2098c69b026e13a201dc17d028e00ea07dc5d31e65030e07d8549018503ee07d80cf010a277a088c3ad0cad03ee59380c313be0ac407d810f14de2b0452580b9098603ce07780f2821f0ef484840fb908a034a06fc5af21361a2407785a905c9037625e80ef01f5)) (q (ReplayFast.packedGroup 6 0x844df8d0f138618fc4ef8543137a05d410382b5139d01f62bc815a804f047401387f50ff203b43c587df0e9e0c4c28a8517035606a4270807d0715033e20c90530bb60362010c2b9004216e40b590a3019d008615c802082870ed40ef4021836e0ae401040cb874205d40e084db027e44ac6b287531c461f7c11680cb217900860a18021000e0762010c143079600843988e8f0da60d5c34681d90b663f3c1778061053e1bb40d8915083b31c3456840218f62089c010857b21aa0ed40bc875f0ec215b438e81d88043008405e41438572050a0f9c9f10096297a0a1c1f3028616e41238cef027a012c3ab874f0e62443415b82270bce0d0c8c141f38572050c0f8c543026a07ae3868b028287008415c80bc809715ec02540e789b6050c1f480e70f9d076601080bd0af607042cc82150e1a028207fc70d157102f63868a40813b02f40f88099827a050451f404b82ee0822013c59901390086386822901fe0ae45318099048e00840ba810b009603545688147099a150458182210dbe0e6c013907e828f298c2cc82490af22bf42b685bb081a0ed43fa86df1cbe1f7c74785130d12154c25540f980962b442cc8579160616ec3fb87d502f9026615c81d901aa3ca419a8fb70c762c0c568813b028e03e404c82490d4e37720ecc2b304520ae4367854b03e61a0c08585090b72134420c81d883d31194353822d1572210483941d983b2103457e41d99c1a19d455c41c58a96290a0ddc57503b106d62a48168832b091c512406da09e01b2021c5d3008505f62bf824c809706640254153833207aa010c46d0041053e22784868143150c5814063856e295202bc335014205f402b806281430f240e281f9028e00ec2af80a081eb19d452240cd82a60eac0e482c90786099417e40cb83d2129c28940c785722c0a02ed15b0b65014e3568268800f012c00382b1048d012e00380c70566012c029856520fe06da025c007019a01740dd8191000e031c2dc805d040606dc0de82270dde0f2c1778175176e0abc2f380811916029428e804b00be09e420b40c78562001e00380cd048e001c06680d102a9001e02e80f50512001c0a78247036e413c7da90a3029615e438680cf1606056c0de80c70052032c36f82370b65032e26d81750b3e070c11580cb0ebe1d840ca87b4829f03d41d59082800f16e44f8822703020d6c83a82b5000e18fc4e180c30322297c0fb817714aa0cf40408d69191e116c26b40f580ba053c2cf81ff036e428c12385790e1a033c0da86b3043203d4575421980ba053c0ff8247036e428c0678175076a08ac78e824a836b05d40e181b516061d4c26d8e230fbe08b428984a7217907fe1d19082829f089c068818081eb0d3c2d986d30c6207fc03a814f031d031e13d80f508d2031c05841d39c261a420afcec105a1032e1da80ca80db164c343806c80bb017413583c9056206dc3778219039609d41d48e2504d2014c0dd81d302be02320e9c3c9039609d41d48e25056206dc37785b701d211c468a82190cf6086c37184e90c323cac14c405d81fe01720c4c1890d750176422805d036e05540ac904f056a08fc12d81c7216202e4261836c80bb017407fc2b90f6206da02ec26b04a203fc02e8251054a03a42cd81d284d717ec13542518bf609420e9c25b03b605640aa823f0172130c0e9426b819a091a128cf9b036d053e2c7814e82bf163c1fe815f09c6141c3b5911c829f13940a78250840b150410242698d62017c07442659d8e0182131ce1f0581098637382fe83af06740eb425d8e6e08c212cc5d30b9e1b72128ca3905fd001e1d186ef000d065638e81948497089c2bc856d036a1504124c4bf15f9091e3868a10848b41d406140cb8aea032a113c70d14c507de26189c283bf05e42b641d9899216ea0cac49d0b8d001e318907f0b6607dc2b2800682b745ec0ad811c83131f4485840738af61664858875500e505fe3838ae2827309544ee4129823a1f34259411d89861bda08cc60d1c9d02561d98226804b0ae40128b0a80f30f1c369835702fe4612013c6691ee5009657082b7004a0acc561402582d61ec408e816b2146179c19f838f012a2c9c53983b3004a41fc74785570ac20a8c14e82a502321b4c1ab852b030a009c03c84991efe0ffc014411d82d609fc85185e7067e0e3c0b58b2714e60ecc01286d31d1e393c30683570233089c5124025964e009457c4095812a043615c816a81430dcc09c4097823a025c1238251197d025e6f6824519c1025615c82b7021a025c04a82b30d0645643758da8812b043404b8199012a048c159868322b23b9c5f68aad0a5e36a41b382b302321bbc14d82a3046e028465d855f075e07641254095856e04345b58097012a0acc8ac8da8812b1bac04a411d9bfa33241248de8812b0acc8ac8b6b012a043415b8da9012f09640c48a8e812b04340cc9159056e2dac1b38095024e1b4c1e582b70dfe0a8c6548dcf1b3609242f34095a2b22dac04a81292146108c7c18dc71b9e10ac6de4095856e04340cc836716d645645f68b150252047404b80950da60f2c37786ff0e020654151829d0ac215040588029059e0cbc1c68edb03be0eba094c2b7021a06641b386d307961bfc152812880ef01dc0c7425986860d145674257825e3b3212ac5a304ad090e2d1818b0d8605dc12a41898682) (ReplayFast.packedGroup 6 0x20c0d2816d02ee3e3c55b8ab90bc61c24562415ba08201e20acc0810572009a0aac2b9016a009a0a9c53313bd04be2e78b52823b046c64581a11a41044673381d282032b1433a8b1e81ff08ec53440f581ea28ca07ec17502ee297a073cba11676066c5db408b8572022c03e40e19b5232a40d08d36815b1b2c050408f88ae011c2034071827602f2012c0710a7a02b4038802514b22b740478ae301160472056cadd011e2b8c07f8a0702022b7c038802514b216c451d813f015a274c7ef87530eae15143ef874f15ae09540418acb034a0f147c340ad80e200948208a58811f03fc503810115be15fc038802514b216c437783cd01d21a24789911f015a10444e9812f0f5a15140478ad915ae039c51d40ad8206009452c807101d244341e686ef01fe281c08085b11e26447c208812f011e28ec09f854500622b5c0418c7c811f16c42c680e1011e02b477f40b18b4a05d407e4025804a2b441d9810b147602c4503810102222b7a058c10b00e214d4058411180e23ac43af8755225a4112012c1110572274a003c007004902ee00380ba816b001c05a4151800e2c9a0a3c0071449050e0038b1c8253001c57c4111800e2b840888ae31d461a24362812905622ad2094c007021628ec2c38e050eb21f243a98e5f1c462b842d780ef229a1a7c5658ad90db6162c56f85c10966132c56b4111800e2b840888a070a7e2b740858a3b0b020ee41588ab50f4a3812088c00715c20ee40858a3b21f61d7c3aa86cb027e4112085c00715c214cc0858ae3022204763848ad08223001c07f8a0702162b8c1dc8adf1d621d8438e8ae1074e415456582552089042e08590a315bd042e003810b15ba2b840718ad101fe281c1d986a5021f1ae4066410b800e14f45704101800e14cc57040ff800e152457040f98e122c5a073c13f01cd036637886f30071033e1c98f5b225903361e590248193168426d86d48183040c04640bd8b1a433a058c0070a9229345938543000e2b8409a8b228143001c526409189164032046c54900f902162d880c08103001c042407d800e02140134079800e2b0a039c4190c66033a038c00715c101760038aac80af1c2453a4041800e29ca01dc0070a922782013c00713c100865858007808206dc01080570082009c0ec82270756345407480530792001c364805f00760d7c10e808c8043015c0208027004206f40ec8227017a001c029835f0b36130c0c480ff02ae01c202bc041036e015c2618041004206f202bc02100e6079c003804100ae428c06680c30af2024202bc02100e601042cf80bd0af2015c07f82030b761fd471190d500ba1cc202bc021008206f48518057018501ce020802703b10106020807300f217ec0c0407985620084020807302b2001c11f854303b6167c1de909104b63d843aa87f7014101ce06880418082009c0bf884514b1010615880410042009c0bf863f0186167c03c84c3031201cc0d4867880f3009c55a4041804e00844e94027804e01040db40678202288a025c1411491010615a807d074e009c0108159016205540a982d5038e020402081811c3e41b40b28079047d01060138041056208fa020c02700420564261807d074e009c0588155038e00840ac859f010201041a9873301de44ba020c2d5004e05540a9859304fe012c0e3820d068600840ac80811966010403386c08163043c03e40a18376152c0ee407d804e00840ac825b0af60ac411f90b10eaa1fdc08e4079841a326a02bc5990311012e773903703c9009e010804b0b72015c0ca80791a2a090488686b90186009c08b8730804f16e40258057032a008403c8241018603a43448d150d7244340de84c30b322bac2bc8177066e009a03cc04b00ae428c38682270b72065401080c302ea06f426181470a8203e202bc0791a2a008402b804b05aa1bbc2db83cd221a01f405e81f1040501f60e583ad223e044401d816680f31c3402582270042015c10181bd098615e403e80bd00f202460a186de80f309d4747907f0da60d5c03c81850aae15840648151054a02c203ec04b0042015c10181350141015e02585b900fa090401080c30b3203fc0de8579098606242dd80bd0fee015c3e2869f021501f602582270b3e00840de807d0dbe428c06190d51c461fd4261825280fb01f40258227038600840de8ea71d1e41fc369835700f2030c2ab85610232150c0c281eb0af2136c38686a7023a07a43fb810b0faa024427883e7093101f6025822701fe00840de80bd21621d4c711807d0dbe435485180c280fb012c01081bd1d4e04a4061404b908a012a039c179076a15e42b6404b80960ad4039863f0042030c2cc864503a2036433c807d13e22954261857903d901f6039804b03a219e431f86450042030c06c90d51c461fd403e8599101e094a039d07d00970ac406c863f0042030c03981a90af2012c514815b13d1012e2bc81f303824354025875f220a27f20e0c15b141906a61e083531d1e1b4c3f9905480e7008431f80c30b3203640948073145206a452b40738af2150c0e080730986050c33c41298a8607040948a29026a29aa0e0cabf026a28ca094ce8f0d1215e403980ef025207120d4c4c3031103b6034818e81b300844e1863f13be03641d38645137a05d42bc905513aa0ed4110856d040a277206cc021137e18fc4ef813513ba)))) (q (q (ReplayFast.packedGroup 6 0x22c5338b0f000e038c58b903301660372004c0f9000e002403680528013290c01584b7000e03e400485870066009c267809b0cea40d405f903e806700ac25b8033001202e4079402b80660024042802b148643444f78752810b01b40134071a1aa2bc2036c0f90796001c2d7803303ce428c2f185490e0215bc37280b5017500ae003802b01f100ce3848b17108a299a004c00914ce1c2458b8abb0066001c1ca90611c46178c3ce8af100e20abc54e4053811a01b450c4033804e0acc55d400980122aec5218709162e001c1c990412146178c29e80c315e22c440d98033004a28641af805302ae0212004c00700122aea074c53d000d02d60cc8af10322296c39740b18a66001a056c549000d02768b28af10322458a040c5e3162d005e20c85db0bb239b400b801907e501f608d81d7023901e619e8ac680db01e429980c30bc62bc468a806d0d72045c0124079872a14cc0618a670bc602c4578406f8a6a001a02fc52d080501762d680068083410400340219e2601bc7cd40078102009c01082d5000d00860128155004a01e4010807d02a205ac04e812900ba051c0bb833b021a0b0c1bd82cd01d202d402f86b1015a01040c883971ada1ae437a81191ad502b62db80ac81d3027409480e90dfe047c02040b5816a0acc013410d82d60f2c177813b00be3bac086413b804201f40a8816b013a04a402e814702ee0cec0749160821b008403e815102d60f2c177809d025201740a381770676017c358810d1a2a04640c88d6b0dea35b2086c02100fa05440b5809d025201740a3817706761bf48b080ad816a02b203cc07902a201f6851816a80f305ac0b08021072a0274094805d028e0cec04a804080bb0564010809d0252020401382b700ba0ce403e87b100820ec41598079073e0f4404e81290f3a388c86a853902a101f6086807c815b07f4013409d813a02040038026813b04fc05a8027057200840b5910d1d1e41fc37783c70c621b4c02085650b2e0bbc0b683b303de1d7c3aa809d00be08bc88483ab22a204ec056413f80fa0d3c003413d9aae066c69841398a7a100a04ec2a706f9026604e8099146900ee012813d0075043e6f88df508523312085c44b1f05041e280825681d703945048a0081bf035c77c40a18142063417b854681a735740698ca881b7422407340d3833634da068cd5b033634d2064c2dd004902860c680a10866109466b40a1999e10b470040938ab23e2a033c0a10a66292a027c09315fe07fc0a1804f0176019c0498aff02da3e3c53481752095019e04d8b1f00ce29a42d583b9004a024c57f804f0176050c0fa8a45074e43a43b0878d2096026c58f809315fe013c05d818b20aa2bca033c0250286019c820802680cf050c0498aff0116291402780bb01b61d5c3eb853d16321a9c0be8067163642cc579409b813600940498aff028603247c7816d01c629142c3804f017603441048af281a34434064c14301262bfc0718a450d8a1ae402780bb14d2026c01280db0ea61e2c32485e315e5026e04980d115fd024e04d80c91636024c522804f0176050c1ca85e302d22bcc53480b186760252049c0c9009e02ec0a18b1b012629a41d980b12091024e049809b8e122c7a049cb1b009e02ec0a185e31a2a2bcc35c83b102ee024c01285870135024e0a185e315e6024c013804f01760cec1928abd07262c6c0bb903d16321acc3f6813b04262a940d584df00e1032629981428127013c05d8143012629a4299853d0a8a2c6c58c86d9161d024e820814280e30ec406f404f8a92050a025c41920a618e4403403b80960092013c027009e270c01d89d70e12278c35189df079a178c37785b10a7a3e6c78989dd01d605b4038858b0a8a15247a089d90b2a12dc2068463181101c6013804f138600ec4eb870913c61a8c4ef853d13ba136c4ed81b5137e15144ec854907d2041c4de403b8126009401d89bd009e270c0138f8f02da14f44ee80c913aa42cc4ef817d0fa61f7c2a280708193024c0128027009e270c29e89dd0d4e022c4df803b137a06fc3c3879b02fa054a049c04f0bf6270a027c04f007626f2027c04f004e034c4ef809313ae1c244f185e313aa043c258409381a6277c2d2804f004e03244f186c50d72024c08540c981a6277c02783b9019226fc2c38d1c8193034c4ef804f004e0e9c82a89d50486056a027c025004e1524027407181922762027c0d3137a277c02789d70766009c38489e30bc614f44ea89dd067602c44df80710609013e02780270a92009c0f391650a660642027c0d113c60ee42d5835b004e00ec4de804f21d2034c3b089df0e3a04fc4df9077208e0eec0ae813913a904fe0138d65027e056e29e89dc809f05cc0ba89d5009e277a085c5e313a9034e299802680cf034c2a481d50eae1e140df806681a714cc040406da13216bc1e68169223e01b201acac100f215242a2853d13fa2aec55f815b14ae032c5198079006a04ec0a080bd021500d62d2817509b6032c51980d315722f443b0871d0a261d3c3af87d5034a10a401a40d380f20e9c0719055158a034c55b40cb8b4a1604065415b80f216c42a28abb0a9227f4560815b1466022c55c8709158a05a41e685e31e261ebc0b08183223e2adc814833b0c7600c4314415b80f214f455f8545157615244fe813f0d961d5c3a7815b13a2) (q (ReplayFast.packedGroup 6 0x6e201ec0070a7a001c2a2803c80f305d45dc403d800e156c70b8013011a04dc2998e6d0ab6078c0488e170092004c0468edb026e464c01e8079004d00f60a986f307020e1c2b486e30dd600f41948067019d03563a38006819f30945a380f9184102d633b800680cf019c05a40c18d9a462a045c0ef192501e603c8103000e030404d80b30162030c0458175056a029404e8c8a8117001c06080b301620ad404d81030186038c03c808b014a41f404e80fd0346295453a833d19321b946474079800e040c03c808d0135007e00f80268197379c79c40b99aae356c0798d54815f3a440b640798a8a020a033c0b900f1013e2c58f5e804b178c003401f8236013a009c0e9002602c415c8b09003e02c4009804114dd007e0038067003e3d1c092858d0162004c15c8f410285007e0128135019605041a083b3015e1e843a781a702e602c4009800715ee178c00f40cb8162004c590406780ce032c1ca80b1002604d40208007056e033c5358a530a8a04c2067c2b700ce032c0588013026a0ecc55580cf1641019e00980668197004c15c80b1161102266508117194d01de6428107190101c603b80710232045c66340779be233140048df880e333040728df280c704646d940579af604646b940358b1a0222009c2b300e2004c01a81770e12040201ac035000e151429e82b300c6004c341813500ae05d4284804100ee06646ae80d716663aa40704077826a06640208007017a19c40a58d5d00ee05fa01ac0070a8a14f4159806300261a0c09a805702ea14240cc80410246049c1ef8f47006a35746e38db501ae3be408b82711b9d00d600980570a1204d4159817701ea2f4401a875f0eaa40d4027401381d2004a063c545018d025600380950b9e15142f58406812b151420c401380c6004c0388057026a0ae40658395012a0d1415b8660819704d402b82b91482032c58140c7892a1e2409780fb08ce10640b28038810f1bac1304071800e16bc2b78509008204d40cc80070bc6064402b817505661a0c03881771ab901c615980630d06021c2848041026a066400385e3032203a402b817500e23572043c0070b1a3d1c0928f4080e32f443af875501ea44b47194063826a015c00380630a7a01c2031c39500c501c60128071018e04d4003839b01aa05da038c2b705660ae409a8057025203a407f8071146628d45168145147d01c615c813500e205d42d280071aca1b2c1dc83b50eae021c3eb817d160a178c57340ff97a202543af834506821d545158fdf1501021e09a82b90566001c51a8ab315a60e742f180e9158e2b347528f1d2255018e043809480af018c0208a290566010402b818101fe04d4012839b01d229aa0c0c0d5000d015e02082b914c6018c0208007145216347a381251e82015a031c181026a0e8402080070a7a1514535813100c505e607c8d76826b05e400340cd835e033206ac4cf0c76035409a41818082088a0bfcca91b6a03e46de4131868a04c20bcc549022905de15c82b3157219d4027415982b232920b6c6151e9e19f20b3c16702da36cc0778dba82db045c0838dae82d7368c6d080f31b4d05a675686ec82cf36e46d880f31b8904d62c585c101263dcc3c48051027d045606681af02ce27c40588a23000e026c4f480b3010214f450f84db026a045401291651419059e0588a23000e026c4f4853d0bf6287c09a802482cb181401540cd944e059400380b1019a1ae42f1853d141a27c45118795143d05964228a2682c3020c6524079816a01e4542833714f501e6504807882bb334c0778cda82b7381c70780f919bd05666e280091b61054e0a98ca1194e03cc6514157991605562878ca282a7054c6d980f91b75054e08780091b5d05462968006824314e40904147801a101a0a2c39f041a0d0c0a086a705ce05f20a1c01f161104fe29e854520d504ee06b8b4b028904c601986c682530e841cf8a32819f0d14067411f80ae298a004c435001101fe03f8008823b0fac004411b898a002208cc4330011045e2188008821f10bc004410d885a0022083c42b001103e6214800881e7109c00440ef884a0022075c40f0011039621b800880c30b24030404b8162012a06ec1b1020d010e2f08042817f14a4098408f8c12023a05cc34506820cec53c40b581ca03ac4fb40b38a8a001a050c53d0b7e16f4800409d811614cc83e81908107020c004409b8142027404d90330176035404589f101de14cc06186c302f21ad43b187610e3e1c742a286bf0011028681980bb01aa009a04ec0e3144d026e83e8a0c8133162c003408786820092036c06d001102163078ebc81031034004407183320262036c10f214e33042168dee80c30d3c63c4053869e018417f4033810e0022015c4610142002600480e9006600ac52180531fbe2c42029c0ad143100ce03687531c46001c0568053140617ec4f682b9006618fc2f18071018500ce05685fb0065014e0368ad7000e1d4c711808100a617ec533408180da02c456a85fb015a2b5406183a306b60afc82a8a9914b60272029d0d50c7a014a036c007016202b40158a4300da285429e8135142501b600380b10eae1f5c29e8b1302fa2c42029c08115e100ce15c89ed143644dc4dd402b800e0024071907d005614cc58b8af1048a1b0c00283bd032d00260048afc8057002457e82b913b2) (ReplayFast.packedGroup 6 0x3a47fc80630dc63c5c04380ff101a030c01d809b01fa0eec105409b9a46043463d4063816603a47fc82b90066007400180ad0162045403180511f0a101c376809b20fa038c12c409b814e3b341d190da812f143c0ce8c80806702cc05680e0803b000c05680b1016603a400e8033011a0efc03c83d5002602641b980a500620f7c658808384e2059a019c0d701be0afc780401d815a027400180b3016203a404981090026029c069809900f202340c89055074a04ec06380dd092d000e0568115016603a4009809b013a03dc08480a707f20dcc1b88377056a000c08082a109a600ec05680b321ee000402480b701620074193859508fe34bc69880f918f9007602480b7016603a437180bf012e11fc09440038162026c056819101ae0fe41bb837106e602740748109014e02cc07b8049016e045400183270dc602fc094809708fe046a001c3f9074a026c08480b1015a035c10f8013013a04ec0c880c301d2029c05980f721ee045419182a1046e0a8c0c7812b022e1b9c53690ad000600ec694801d0066020c4e586531389007663b8cad190e32046398c8918fe1a4c312865f01d602a400e4117813602c405680e9016603dc87b80770166054a05ac0130169042605880ad0bf645940c840f78026038615a80a4813702b408a80b301d2004c1de82b520ee0f5405283a3027d025e03e90f702a501ee04080831945018e031806080ef035c0c883231c561bb2027c04f00ee37d40728df680ef043c0868df880c7018c406819b034204346b3406f992e041c64a406380c2013c406819d192e041c6494037816200da030c07700de35140868d46806f02b4074805f00c601847fc809b012e01ec7158099006d034e05d801f0ff9026e06980e900be43dc031806100263c2404d40dd824e123401b409b81360452069c0e900be018c030801301ee03fc13140619ff203741f183ab00c1026e0a580c513f601da04bc34f05fd022e2b8807f9c5e02fc376406f80ee05040728d4280c702c4037809300c501be02f80e90132100c056876a80c7018c02f80e9015a1dac1f0406380be03a4026900d080e174c1f280d5016201bc795808d00c501be0e58063815a064202fd0f702cd015e08b8057001203946b8405d8116324202dc15901ca018a02cc10d021e35ea027ccc51986041c663403781ae00be0468078805b0784011c09900f1000e0018023005a00ba00dc001009202dc7fa80510a02122c23f814f0252174c00d813300de13a2017cdbd021e373a016c02d000605fa016cf17015a1bac07081148047004c0018cd90162008a007c049016e100c200800f0ba617440b1846b0251008e04080c280370144099884915d1000e0018147195200246e7400380be016400180d30eba056c0908ded0402016c011823d00fe006c04b8ff9005e3b440a88d4b19f2106481785d520a6186c6bf8d1f1bae0c3c09680a9009d008e3ae8ded17da008c87b8eed1afe375c18780370eea1de473d874b0136142402e851b02a23cb47958ff91a9633e46f28f8d005a17bc2e782111cca0b5409b409b9dda375c3ae8ded21ee35fc01b877b0e522fb404d8e1101ea17542808d1f1a96042482d41218242056e02c8e09028f02c4689405f9b6a06b402f800d1cca173c0a884008007317c61e8609000504863048d131ce600340a8840680b30164069ccd10162051a02cc0e51b6a016406981ad17da026c07a85011a92066c87b8d7c81a701640728bed0a4a034c04d8dc681a73fd406940f1815203c202cc0e517da048404d8023028e14240a885230a4a3fe46eb8d7d1b12338c3ae80590bee093c6f5830f006e1dd43bc8e7b0e960844796817b05aa35240958216828f03a407ace6d028e1062011c06f004603d473681478b9e051a090c0bb0046048204dc049016e11fc04d81290a360536736841900321a620a5c033007601de03b8c828293004c78a414582b6057408c810d1c0505060878107190503c6078816f02e20972078c201029a05243bd8735046205cc078409b813602dc27b8128827f029c03e413987ca04a2098cd351a6203cc697412f86fe0e140e580b10dc646040c841298ae200061bc800081b7036c05d4117992a324408b8c96809f05243ba8230800f013c00340c7818e001a093c13f000d027604e80068143028400341258f12001a091cf95000d017e02f8006823704e4003404b8096001a049c093000d02f605e800681ef03dc00340e381c6001a055c0ab000d04467a0800680cb01940034103a04a001a00ac015000d04063c8800681ff411c00340fb9f1e001a07ad0eb000d03be8188006819f3bfc00340b78b7a001a04dc589000d02362d8800680f3170400340498b7e001a01ec58d000d00d6003858b0c5e0442011c53f000d000601e8007006a000401185490a7a02cc08180a5056a029c37781b900762e8a01ac0070002008c2a4853d014e02cc01e8115010600d201ec013004d00d601d8b368003008c0008381070e42042108013000e152429e8de70a8a1bbc8c980270372020c59e4023800e0e0401e9099011a420400390990ab6385c0a58533013615140f180490dde050c03c811f006a05d45dc80070a6600041c0838700ea2ccc0c8802307d9026e0038563070202dc0fc911f032501e63778027023e020c03c8f011679023600386ef0136))) (q (q (ReplayFast.packedGroup 6 0x1487b80e90162042c736800d0832173c2038007016e012c17a8001008d001e6ad8d550012322a000c0ad0166001487b80b101d2000c0858e6d001a006402480b70002001c0a68011025212044248de70832173c203861b00aa175474886eb06b60d84112852f018a2aa467d8ce51a5631f46908d2f023a0414078401181d2001405980b11cda003420c85cf080e000c3758024800f39b40068017039e07240e680db1bce00a2002c01300061bac05980ad000a001c0a98c010035001e00180b3015a03a4052835d0081001600186e5000a004c37480b3016202b40038011014a0d7413380c3002a143c6988dc10192361a00acd211ac203246a74011800e000c372800500261bac05980b1015a030c0ab8115027a043c06840078026000c37580b3016202b4074800702a600541a98010802b012405b876b0322101c20181cb0ba611fc09c4011802602c406180e90166000c375800702a602440678ff9015a0d3c1aa83190a5e020401f8d30800f000c05980b1015a02941aa8030800702cc05880ad01d2001c00880130046000c012801d08ce00540a980cb026200840188f01008a014c01d8114804303a405680b30006004c0118007002a054c0658020802b02c40598003015a03a408590f71cda379c00a402597d22f6c079800917c2042c59d401d8046004401280b7013202cc05880e902520074016814d0043008c00380b3015a05ac09880210229000e01180250022072401786510006120400e402f802200940e480230026001c05980b1015a03a4016848101de0eac039804102a5000e0118007000602cc05880ad01d202f4039816b02620084066402d804a02dc00880990252008c00080b101d200da011c0b10166344c0018013018602b401180cd004f01ec0134025815a04540098011013202c401e80ad004a00bc0c84025804a08cc01980250c6a02cc00380111ef200b2012c0250166001c05880331a2600f4021806d0dc6000c01a83c31d1619841a2834315a100d60128007016200cc01e86e3002202b432c8655025e00d401c815f014500e606c8011013203a404683c501820f9472b8038808700cc0088007016602c405680691e0200c4052911b01ae0f1412f86590caa04940608186808304dc79c403d806600f405980ad004500f600980b3000e02c40198d1300da01740cf86e3028a055406140338166001c01980ad00be045402780568067001c05980b10216059a008c007016602c405680bb002201040198043009200f4085804f80e2067c0448ca48087004405980b120a6010c0208033016602c40088e91015a02ec074804f0396023400b404f865603f457b817314dd011e03a81428087000406a4041816643dc008403d816602c40088e491f0202b4074803d0092379c00980d2806702c401980b31a260042019c011000e02cc05880e90066015c05b804900022edc00b4037814204cc842816880670044058810a8047004c13880a48043067405c4011816a004200ec001009202dc05880e900fe04a2008c0ad000e02cc008801301060292008c013015a02ec059801f02c2009a007c06f1925002e02c8d7901ca35da003c033000602cc05880ad01d2001c00d800f00160074008808f00fa033200ec0bb07be01f2008c0070002012405b8033016203a423f8571003a004427490850d2e1bb200ec007000200cc05b804908fe15c407480ad016202cc007800b0036004c20385d309d2006404f801580fa0452005c001009202dc06b84070806174c23f800a801f001c0008049016e00cc05980b101d200541e281f9003a003c23f808a803b000402480b7016603a4749860908fe15c41f285db0086197200ac007016e02cc05880ad01d2005400e8a6c802b02b400380b7016200740038049016602c405680e9080e38ac20186ed08fe09642e48f1300421042003c0ad0162018c003808d002a00763b582f4802b03a405680b1016600cc0318015000e02340118041003a3fe40018e2b05fe07ec04f804f00ce09cc1508100802b023406a8ff900a23e1474e840720d6174c00a8fff1e55005604c8f5f002a0dc458380ef014d001e031808d004602cc0748006804702cc07480231d25001e0038047011a0f140fc8ff9047200da003d06b08060194055800680830104031404d809a014406740638026018c0268047050a1aac0134063815a000c00980b10186007405980e914da100c04c811100d6018c03ac0cd02ea047a035c0b301d229b47fc80b1015a00dc03b8f0104e5018e6ab8d5b020e3562019c033015a300405980e91ff202c40e5819106ee0e1417c8bb717422f341a38bd4807f03140664033839a072c05980e91ff2000c05880ad004a00cc06b80ed031e29b42b5807504e61982019c025015a30041bf8385000602cc0748f5d06521b8c019803f01ce0332019cff900d608d42b58660803b02c40748094800702cc05880e900c603d404b82b90066007400180b3010e015a04bc063016202cc68940878572007407d80ad0162045406180fd016602c403180e9015e01ca031c2b90066007407d8003015a02c408a80b301d2018c01586e3028a030c043805d01fa41f4107405d80ba35c40bc8c9480bb017408681191add021e036880d010e026c0d0805c810f067c04b4063857200cc00e80fb000602b405881150166) (ReplayFast.packedGroup 2 0x3a47fc86e90dca02c405680d70012002c1ad835301fa044a005c03b008e1e0c08140098016003a003c0050002000c37580b301d202140b34005800a000c0598148800b02cc00281350162004c01380c2800b000400186eb016602c4074810b01ea024c0ac81230026007a000c0ad022a02cc00186eb015a)) (q (ReplayFast.packedGroup 1 0x24835810b02b2016c0444009816602c42f54007800a04d400080030dd602cc0748007005641ac246804d00f2023400080b300061bac015805100c2) (ReplayFast.packedGroup 0 0x400186eb016602c40748005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25927 : (runProg 6 (evenMask 217) (s25927,get4 s25927 0) p25927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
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
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h80 h87 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,Z6358,Z1759,Z1759⟩,⟨(R u49 Z2531 49),Z7735,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z158,Z4062,Z158,Z158⟩,⟨Z1102,Z5345,Z1102,Z1102⟩,⟨Z1954,Z6755,Z1954,Z1954⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z348 u103 103),Z4275,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1358,Z5733,Z1358,Z1358⟩,⟨(R u108 Z2177 108),(R (R Z7069 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z543,Z4599,Z543,Z543⟩,⟨(R u93 Z1492 93),Z6096,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z931,Z5042,Z931,Z931⟩,⟨(R Z1817 u103 103),Z6496,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2578 49)⟩,⟨⟨Z190,(R (R Z4107 u56 56) u120 120),Z190,Z190⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5383,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u39 Z1984 39),(R (R Z6783 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2946⟩,⟨⟨(R u88 Z389 88),Z4427,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1403,(R (R Z5839 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u108 Z2220 108),(R (R Z7173 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3339⟩,⟨⟨Z579,Z4691,Z579,Z579⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6174 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7434 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R (R Z5144 u56 56) u120 120),Z992,Z992⟩,⟨Z1848,Z6560,Z1848,Z1848⟩,(R u113 Z2617 113)⟩,⟨⟨Z270,Z4164,Z270,Z270⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R Z5495 u56 56) u120 120),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R u39 Z2037 39),Z6829,(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3017⟩,⟨⟨Z475,(R (R Z4498 u56 56) u120 120),Z475,Z475⟩,⟨Z1425,Z5978,Z1425,Z1425⟩,⟨(R u124 (R u108 Z2282 108) 124),Z7248,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3399⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4768,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1583 93),Z6260,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7458 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4016,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1026 88),Z5263,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1867,Z6658,Z1867,Z1867⟩,(R u49 Z2694 49)⟩,⟨⟨Z295,Z4219,Z295,Z295⟩,⟨Z1329,(R (R Z5643 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u45 Z2096 45),Z6869,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨Z506,(R (R Z4540 u56 56) u120 120),Z506,Z506⟩,⟨(R u124 Z1457 124),Z6032,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2319 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3463⟩,⟨⟨(R Z720 u80 80),(R (R Z4894 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6314 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z7496,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3793,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4991,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z6386,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z7754,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z162,Z4075,Z162,Z162⟩,⟨(R Z1121 u24 24),Z5354,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1962,Z6762,Z1962,Z1962⟩,Z2787⟩,⟨⟨Z360,Z4286,Z360,Z360⟩,⟨Z1368,(R (R Z5739 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2189,(R (R Z7076 u16 16) u80 80),Z2189,Z2189⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z555,(R (R Z4608 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1497 93),Z6114,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3845,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z957 u23 23),(R (R Z5069 u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1822,Z6504,Z1822,Z1822⟩,(R u49 Z2589 49)⟩,⟨⟨(R u1 Z195 1),Z4120,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1190 87),(R (R Z5399 u56 56) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u39 Z1996 39),(R (R Z6788 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z401 u80 80),Z4442,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1409,(R (R Z5859 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2231,(R (R Z7188 u16 16) u80 80),Z2231,Z2231⟩,Z3357⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4695 u56 56) u120 120),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1531 93),Z6200,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7439 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R (R Z5174 u56 56) u120 120),Z999,Z999⟩,⟨(R u108 Z1852 108),Z6580,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z281,(R (R Z4175 u56 56) u120 120),Z281,Z281⟩,⟨(R u93 Z1281 93),Z5593,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z6834,Z2048,Z2048⟩,(R u124 Z3026 124)⟩,⟨⟨Z489,Z4516,Z489,Z489⟩,⟨Z1440,Z5992,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2287 108) 124),Z7267,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4789,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 (R u87 Z1593 87) 93),Z6280,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u49 Z2500 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4027,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1030,(R (R Z5281 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u109 Z1906 109),Z6676,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2734⟩,⟨⟨Z299,Z4231,Z299,Z299⟩,⟨Z1335,Z5658,Z1335,Z1335⟩,⟨Z2133,(R (R Z6933 u16 16) u80 80),Z2133,Z2133⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z510,Z4564,Z510,Z510⟩,⟨(R u29 Z1470 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z7345,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3489⟩,⟨⟨Z741,(R (R Z4917 u56 56) u120 120),Z741,Z741⟩,⟨Z1723,(R (R Z6326 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z7583,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R (R Z5008 u56 56) u120 120),Z907,Z907⟩,⟨(R u39 Z1782 39),Z6416,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2555 113),Z7803,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z167,Z4083,Z167,Z167⟩,⟨(R u88 Z1134 88),(R (R Z5369 u56 56) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1971,Z6769,Z1971,Z1971⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4328,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1383,(R (R Z5770 u56 56) u120 120),Z1383,Z1383⟩,⟨(R Z2210 u44 44),(R (R Z7080 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3318⟩,⟨⟨Z561,(R (R Z4659 u56 56) u120 120),Z561,Z561⟩,⟨(R u29 Z1502 29),Z6132,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3850,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z962 u23 23),Z5081,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1830,Z6520,Z1830,Z1830⟩,(R u113 Z2603 113)⟩,⟨⟨Z244,Z4146,Z244,Z244⟩,⟨(R u88 (R u87 Z1229 87) 88),(R (R Z5414 u56 56) u120 120),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨(R u39 Z2001 39),Z6793,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z4456 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z5956,Z1413,Z1413⟩,⟨(R u108 Z2273 108),(R (R Z7193 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3376⟩,⟨⟨(R u108 Z595 108),(R (R Z4719 u56 56) u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1554 29),Z6220,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3979,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,Z5196,Z1009,Z1009⟩,⟨Z1856,Z6596,Z1856,Z1856⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨Z286,Z4203,Z286,Z286⟩,⟨(R u93 Z1293 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6843,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3031 124)⟩,⟨⟨Z496,Z4526,Z496,Z496⟩,⟨Z1445,Z6000,Z1445,Z1445⟩,⟨(R u45 Z2301 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3437⟩,⟨⟨Z671,(R (R Z4809 u56 56) u120 120),Z671,Z671⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6298 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2507 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4035 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1034 88),Z5302,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1937,Z6704,Z1937,Z1937⟩,(R u62 Z2752 62)⟩,⟨⟨(R Z321 u23 23),(R (R Z4240 u56 56) u120 120),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1344,(R (R Z5668 u56 56) u120 120),Z1344,Z1344⟩,⟨(R Z2157 u44 44),(R (R Z6940 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z515,(R (R Z4574 u56 56) u120 120),Z515,Z515⟩,⟨(R u93 Z1484 93),Z6062,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z7354,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3496⟩,⟨⟨(R Z748 u16 16),(R (R Z4933 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1733,(R (R Z6336 u16 16) u80 80),Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z7689,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3814,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R Z5017 u56 56) u120 120),Z926,Z926⟩,⟨(R Z1812 u103 103),Z6432,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2574⟩,⟨⟨Z185,Z4088,Z185,Z185⟩,⟨Z1146,Z5376,Z1146,Z1146⟩,⟨Z1975,Z6777,Z1975,Z1975⟩,(R u113 Z2928 113)⟩,⟨⟨(R u88 Z382 88),(R (R Z4354 u56 56) u120 120),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1394,(R (R Z5798 u56 56) u120 120),Z1394,Z1394⟩,⟨Z2215,Z7120,Z2215,Z2215⟩,Z3326⟩,⟨⟨Z565,Z4672,Z565,Z565⟩,⟨(R u29 Z1506 29),Z6148,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z980 87),Z5122,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1840 u44 44),Z6540,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u113 Z2613 113)⟩,⟨⟨Z261,Z4154,Z261,Z261⟩,⟨(R u88 (R u87 Z1235 87) 88),(R (R Z5460 u56 56) u120 120),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨(R u39 Z2031 39),Z6807,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2999⟩,⟨⟨Z455,Z4486,Z455,Z455⟩,⟨Z1418,Z5968,Z1418,Z1418⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z7199 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3392⟩,⟨⟨(R u108 Z606 108),Z4736,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1569 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2435,(R (R Z7453 u16 16) u80 80),Z2435,Z2435⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3998,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1020 88),(R (R Z5243 u56 56) u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u108 Z1861 108),Z6616,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u124 Z2669 124)⟩,⟨⟨Z290,Z4212,Z290,Z290⟩,⟨Z1322,(R (R Z5621 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2083,Z6851,Z2083,Z2083⟩,Z3038⟩,⟨⟨Z502,Z4532,Z502,Z502⟩,⟨Z1451,Z6014,Z1451,Z1451⟩,⟨(R u109 Z2315 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3455⟩,⟨⟨Z714,(R (R Z4864 u56 56) u120 120),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6309 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),Z5340,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,(R (R Z6733 u16 16) u80 80),Z1946,Z1946⟩,Z2770⟩,⟨⟨(R u87 Z332 87),Z4253,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1354,(R (R Z5698 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u108 Z2166 108),Z7022,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3211⟩,⟨⟨Z531,Z4588,Z531,Z531⟩,⟨(R u93 Z1488 93),Z6080,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7364,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3503⟩,⟨⟨(R Z773 u80 80),Z4943,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1750,(R (R Z6341 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u49 Z2527 49),Z7706,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4981,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,Z6366,Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z7739,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z159,Z4070,Z159,Z159⟩,⟨Z1114,Z5347,Z1114,Z1114⟩,⟨Z1956,Z6756,Z1956,Z1956⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z353,Z4277,Z353,Z353⟩,⟨Z1359,(R (R Z5734 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u108 Z2178 108),(R (R Z7071 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z3261 u128 128)⟩,⟨⟨Z544,Z4600,Z544,Z544⟩,⟨(R u93 Z1493 93),Z6108,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7400 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R Z5043 u56 56) u120 120),Z932,Z932⟩,⟨Z1818,Z6498,Z1818,Z1818⟩,(R u49 Z2579 49)⟩,⟨⟨Z191,(R (R Z4108 u56 56) u120 120),Z191,Z191⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5385,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u39 Z1987 39),(R (R Z6784 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u62 Z2952 62)⟩,⟨⟨(R u88 Z391 88),Z4430,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1406,(R (R Z5843 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u108 Z2223 108),Z7179,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3351⟩,⟨⟨(R Z586 u16 16),Z4692,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R (R Z5153 u56 56) u120 120),Z993,Z993⟩,⟨(R u108 Z1849 108),Z6564,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2626⟩,⟨⟨Z275,Z4167,Z275,Z275⟩,⟨Z1254,(R (R Z5499 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u39 Z2039 39),Z6830,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3018⟩,⟨⟨Z478,(R (R Z4499 u56 56) u120 120),Z478,Z478⟩,⟨Z1427,Z5980,Z1427,Z1427⟩,⟨(R u124 (R u108 Z2284 108) 124),Z7257,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3415⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4780 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u87 Z1590 87) 93),Z6264,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u49 Z2490 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4022,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1027 88),(R (R Z5264 u56 56) u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1871,Z6660,Z1871,Z1871⟩,(R u113 Z2708 113)⟩,⟨⟨Z296,Z4226,Z296,Z296⟩,⟨Z1330,(R (R Z5649 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z507,Z4551,Z507,Z507⟩,⟨(R u124 Z1458 124),Z6036,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2320 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨(R Z721 u80 80),(R (R Z4900 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6316 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z7516,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4992,Z883,Z883⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z7770,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z164,Z4078,Z164,Z164⟩,⟨(R u88 Z1122 88),(R (R Z5359 u56 56) u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1963,(R (R Z6764 u16 16) u80 80),Z1963,Z1963⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z366,(R (R Z4298 u56 56) u120 120),Z366,Z366⟩,⟨Z1369,(R (R Z5743 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2203,(R (R Z7077 u16 16) u80 80),Z2203,Z2203⟩,(R u64 Z3274 64)⟩,⟨⟨Z557,Z4619,Z557,Z557⟩,⟨(R u93 Z1498 93),Z6120,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R Z958 u23 23),Z5075,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1824,Z6510,Z1824,Z1824⟩,(R u49 Z2590 49)⟩,⟨⟨(R u65 Z221 65),Z4123,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1193 87),(R (R Z5404 u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u39 Z1998 39),(R (R Z6789 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z2975 124)⟩,⟨⟨Z406,Z4447,Z406,Z406⟩,⟨Z1410,(R (R Z5865 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2235,(R (R Z7189 u16 16) u80 80),Z2235,Z2235⟩,Z3359⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4696 u56 56) u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1532 93),Z6204,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R (R Z5179 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u108 Z1853 108),Z6584,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2651 u56 56)⟩,⟨⟨Z282,(R (R Z4176 u56 56) u120 120),Z282,Z282⟩,⟨(R u93 Z1286 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,Z6839,Z2067,Z2067⟩,(R u124 Z3028 124)⟩,⟨⟨Z491,Z4518,Z491,Z491⟩,⟨Z1441,Z5994,Z1441,Z1441⟩,⟨(R u124 (R u108 Z2288 108) 124),Z7278,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4792,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z6288,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u49 Z2502 49),(R (R Z7465 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,(R (R Z5294 u56 56) u120 120),Z1031,Z1031⟩,⟨(R Z1920 u103 103),Z6680,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u62 Z2742 62)⟩,⟨⟨Z300,Z4235,Z300,Z300⟩,⟨Z1336,(R (R Z5659 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2136,(R (R Z6935 u16 16) u80 80),Z2136,Z2136⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z511,Z4567,Z511,Z511⟩,⟨(R u29 Z1473 29),Z6046,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z7348,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3491⟩,⟨⟨(R Z745 u16 16),Z4924,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1727,(R (R Z6328 u16 16) u80 80),Z1727,Z1727⟩,⟨(R u113 Z2520 113),Z7607,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,Z5014,Z920,Z920⟩,⟨(R u39 Z1783 39),Z6420,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2556 113)⟩,⟨⟨Z172,Z4084,Z172,Z172⟩,⟨(R u88 Z1137 88),Z5372,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1972,Z6770,Z1972,Z1972⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4342,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1384,(R (R Z5775 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2211 u44 44),Z7084,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3319⟩,⟨⟨Z562,(R (R Z4660 u56 56) u120 120),Z562,Z562⟩,⟨(R u29 Z1503 29),Z6136,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3852,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z967 87),(R (R Z5098 u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1831,Z6524,Z1831,Z1831⟩,(R u113 Z2604 113)⟩,⟨⟨Z247,Z4148,Z247,Z247⟩,⟨(R u88 (R u87 Z1230 87) 88),Z5432,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u39 Z2002 39),Z6795,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u65 Z441 65),Z4470,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,Z5958,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z7194 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3378⟩,⟨⟨Z599,(R (R Z4720 u56 56) u120 120),Z599,Z599⟩,⟨(R u29 Z1556 29),Z6224,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3982,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1016 88),Z5202,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u108 Z1858 108),Z6606,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u124 Z2662 124)⟩,⟨⟨Z287,Z4206,Z287,Z287⟩,⟨Z1304,Z5607,Z1304,Z1304⟩,⟨(R (R Z2079 u103 103) u120 120),Z6846,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u124 Z3032 124)⟩,⟨⟨Z497,Z4527,Z497,Z497⟩,⟨(R u124 Z1446 124),Z6006,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2306 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3451⟩,⟨⟨(R Z693 u16 16),(R (R Z4834 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u88 Z1643 88),(R (R Z6300 u16 16) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2508 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4036 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,(R (R Z5303 u56 56) u120 120),Z1039,Z1039⟩,⟨Z1940,Z6714,Z1940,Z1940⟩,Z2753⟩,⟨⟨Z328,Z4250,Z328,Z328⟩,⟨Z1347,(R (R Z5676 u56 56) u120 120),Z1347,Z1347⟩,⟨(R Z2158 u44 44),(R (R Z6941 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z518,(R (R Z4575 u56 56) u120 120),Z518,Z518⟩,⟨(R u93 Z1485 93),Z6064,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z7356,Z2329,Z2329⟩,Z3498⟩,⟨⟨Z750,Z4939,Z750,Z750⟩,⟨Z1735,(R (R Z6337 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z7691,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,Z5020,Z927,Z927⟩,⟨(R Z1813 u103 103),Z6436,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2575⟩,⟨⟨Z187,Z4094,Z187,Z187⟩,⟨(R u88 (R u87 Z1175 87) 88),Z5377,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1976,(R (R Z6779 u16 16) u80 80),Z1976,Z1976⟩,(R u113 Z2933 113)⟩,⟨⟨Z383,(R (R Z4356 u56 56) u120 120),Z383,Z383⟩,⟨Z1395,(R (R Z5803 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u108 Z2217 108),Z7137,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3328⟩,⟨⟨Z567,(R (R Z4678 u56 56) u120 120),Z567,Z567⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6152,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7418 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R (R Z5123 u56 56) u120 120),Z986,Z986⟩,⟨Z1845,Z6548,Z1845,Z1845⟩,(R u113 Z2614 113)⟩,⟨⟨Z262,Z4155,Z262,Z262⟩,⟨(R u88 Z1238 88),(R (R Z5469 u56 56) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u39 Z2032 39),Z6809,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3011⟩,⟨⟨Z459,Z4487,Z459,Z459⟩,⟨Z1419,(R (R Z5970 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u108 Z2279 108),(R (R Z7200 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3393⟩,⟨⟨(R u108 Z607 108),Z4741,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1580 93),Z6244,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7455 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1021 88),Z5248,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u108 Z1862 108),Z6620,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u124 Z2674 124)⟩,⟨⟨Z291,Z4215,Z291,Z291⟩,⟨Z1323,Z5632,Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6854,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3044⟩,⟨⟨Z503,Z4535,Z503,Z503⟩,⟨(R u124 Z1452 124),Z6016,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3458⟩,⟨⟨Z715,(R (R Z4872 u56 56) u120 120),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6310 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3713⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5341,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1948,Z6748,Z1948,Z1948⟩,Z2779⟩,⟨⟨(R u87 Z334 87),Z4254,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1355,(R (R Z5704 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u108 Z2173 108),(R (R Z7038 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u64 Z3216 64)⟩,⟨⟨Z536,Z4594,Z536,Z536⟩,⟨(R u93 Z1489 93),Z6084,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z7371,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3505⟩,⟨⟨(R Z774 u80 80),(R (R Z4948 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1752,(R (R Z6342 u16 16) u80 80),Z1752,Z1752⟩,⟨(R u49 Z2528 49),Z7707,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4985,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z6368,Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z7742,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z160,Z4071,Z160,Z160⟩,⟨(R Z1116 u24 24),Z5352,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1957,Z6758,Z1957,Z1957⟩,(R Z2785 u126 126)⟩,⟨⟨Z354,Z4278,Z354,Z354⟩,⟨Z1360,Z5737,Z1360,Z1360⟩,⟨Z2182,(R (R Z7073 u16 16) u80 80),Z2182,Z2182⟩,Z3263⟩,⟨⟨Z546,Z4603,Z546,Z546⟩,⟨(R u93 Z1494 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R (R Z5047 u56 56) u120 120),Z933,Z933⟩,⟨Z1819,Z6500,Z1819,Z1819⟩,(R u49 Z2586 49)⟩,⟨⟨Z192,Z4118,Z192,Z192⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5386 u56 56) u120 120),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u39 Z1989 39),(R (R Z6785 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2956⟩,⟨⟨(R u88 Z395 88),Z4431,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1407,(R (R Z5849 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u108 Z2224 108),Z7180,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3352⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4693 u56 56) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1528 93),Z6184,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R (R Z5161 u56 56) u120 120),Z997,Z997⟩,⟨Z1850,Z6572,Z1850,Z1850⟩,Z2628⟩,⟨⟨Z276,Z4171,Z276,Z276⟩,⟨(R u29 Z1255 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,Z6831,Z2043,Z2043⟩,(R Z3021 u60 60)⟩,⟨⟨Z483,(R (R Z4500 u56 56) u120 120),Z483,Z483⟩,⟨Z1430,Z5986,Z1430,Z1430⟩,⟨(R u124 (R u108 Z2285 108) 124),Z7259,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3417⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4786,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1591 93),Z6272,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4023,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1028 88),Z5271,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6664,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z297,Z4227,Z297,Z297⟩,⟨Z1332,Z5653,Z1332,Z1332⟩,⟨(R u109 Z2116 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z508,Z4556,Z508,Z508⟩,⟨(R u124 Z1459 124),Z6040,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2321 109),Z7323,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3467⟩,⟨⟨Z722,Z4906,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6318 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z7552,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,(R (R Z4998 u56 56) u120 120),Z894,Z894⟩,⟨(R u39 Z1770 39),Z6408,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),Z7771,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z165,Z4080,Z165,Z165⟩,⟨(R u88 Z1132 88),Z5363,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1967,Z6766,Z1967,Z1967⟩,(R u87 Z2828 87)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4300 u56 56) u120 120),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1370,(R (R Z5749 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2205,(R (R Z7078 u16 16) u80 80),Z2205,Z2205⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z559,Z4620,Z559,Z559⟩,⟨(R u93 Z1499 93),Z6126,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z959 u23 23),Z5077,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1825,Z6512,Z1825,Z1825⟩,(R u49 Z2591 49)⟩,⟨⟨(R u65 Z227 65),Z4126,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1200 87),(R (R Z5408 u56 56) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u39 Z1999 39),(R (R Z6790 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u1 Z408 1),Z4451,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,Z5890,Z1411,Z1411⟩,⟨(R u108 Z2269 108),(R (R Z7191 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3372⟩,⟨⟨Z593,Z4707,Z593,Z593⟩,⟨(R u93 Z1534 93),Z6212,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3976,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R (R Z5183 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1854,Z6588,Z1854,Z1854⟩,(R Z2652 u60 60)⟩,⟨⟨Z284,Z4187,Z284,Z284⟩,⟨(R u93 Z1287 93),Z5601,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2069,Z6840,Z2069,Z2069⟩,(R u124 Z3029 124)⟩,⟨⟨Z492,Z4519,Z492,Z492⟩,⟨Z1442,Z5996,Z1442,Z1442⟩,⟨(R u108 Z2290 108),Z7290,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3433⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4793,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4031,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1032 88),Z5298,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1924,Z6692,Z1924,Z1924⟩,(R u62 Z2743 62)⟩,⟨⟨(R u39 Z304 39),Z4236,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1341,Z5663,Z1341,Z1341⟩,⟨Z2144,(R (R Z6937 u16 16) u80 80),Z2144,Z2144⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨(R u29 Z1477 29),Z6052,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z7350,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3493⟩,⟨⟨(R Z746 u16 16),Z4927,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1729,(R (R Z6330 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u113 Z2521 113),Z7618,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,Z5015,Z923,Z923⟩,⟨Z1789,Z6426,Z1789,Z1789⟩,(R u113 Z2557 113)⟩,⟨⟨Z174,Z4086,Z174,Z174⟩,⟨Z1138,Z5373,Z1138,Z1138⟩,⟨Z1973,Z6771,Z1973,Z1973⟩,(R Z2916 u61 61)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4351,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1385,(R (R Z5779 u56 56) u120 120),Z1385,Z1385⟩,⟨(R Z2212 u44 44),Z7091,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3320⟩,⟨⟨Z563,Z4670,Z563,Z563⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6140,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2381 u126 126),(R (R Z7414 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,Z5116,Z970,Z970⟩,⟨Z1834,Z6528,Z1834,Z1834⟩,(R u113 Z2605 113)⟩,⟨⟨Z251,Z4151,Z251,Z251⟩,⟨(R u88 (R u87 Z1232 87) 88),(R (R Z5439 u56 56) u120 120),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨(R u39 Z2003 39),Z6800,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2992⟩,⟨⟨(R u65 Z446 65),Z4472,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1415,Z5960,Z1415,Z1415⟩,⟨(R u108 Z2275 108),(R (R Z7196 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3384⟩,⟨⟨(R u108 Z600 108),Z4733,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1565 29),Z6228,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3641⟩⟩,⟨⟨⟨Z88,Z3983,Z88,Z88⟩,⟨Z1017,(R (R Z5204 u56 56) u120 120),Z1017,Z1017⟩,⟨(R u108 Z1859 108),Z6608,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u124 Z2663 124)⟩,⟨⟨Z288,Z4207,Z288,Z288⟩,⟨Z1307,Z5611,Z1307,Z1307⟩,⟨(R (R Z2080 u103 103) u120 120),Z6848,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 Z3034 124)⟩,⟨⟨Z498,Z4528,Z498,Z498⟩,⟨(R u124 Z1448 124),Z6008,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7297 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3452⟩,⟨⟨(R Z694 u16 16),(R (R Z4845 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6306 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2509 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z5309 u56 56) u120 120),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1943,(R (R Z6716 u16 16) u80 80),Z1943,Z1943⟩,(R u62 Z2754 62)⟩,⟨⟨(R u87 Z329 87),Z4251,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1348,(R (R Z5689 u56 56) u120 120),Z1348,Z1348⟩,⟨(R Z2159 u44 44),(R (R Z6943 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u64 (R u62 Z3169 62) 64)⟩,⟨⟨Z519,(R (R Z4576 u56 56) u120 120),Z519,Z519⟩,⟨(R u93 Z1486 93),Z6068,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z7357,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩,⟨⟨(R Z771 u80 80),Z4940,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1736,(R (R Z6338 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z7697,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,(R (R Z5025 u56 56) u120 120),Z929,Z929⟩,⟨(R Z1814 u103 103),Z6440,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2576 49)⟩,⟨⟨Z188,Z4099,Z188,Z188⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5378 u56 56) u120 120),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u39 Z1978 39),(R (R Z6780 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u88 Z385 88),Z4423,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1396,(R (R Z5807 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u108 Z2218 108),Z7150,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3333⟩,⟨⟨Z568,(R (R Z4679 u56 56) u120 120),Z568,Z568⟩,⟨(R u29 Z1508 29),Z6156,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R (R Z5134 u56 56) u120 120),Z989,Z989⟩,⟨(R u108 Z1846 108),Z6552,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u113 Z2615 113)⟩,⟨⟨Z263,Z4156,Z263,Z263⟩,⟨(R u88 Z1241 88),(R (R Z5477 u56 56) u120 120),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u39 Z2034 39),Z6812,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3012⟩,⟨⟨Z471,Z4491,Z471,Z471⟩,⟨Z1421,(R (R Z5972 u16 16) u80 80),Z1421,Z1421⟩,⟨(R u124 (R u108 Z2280 108) 124),Z7224,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3394⟩,⟨⟨(R u108 Z611 108),(R (R Z4747 u56 56) u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 (R u87 Z1581 87) 93),Z6252,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u108 Z2466 108),(R (R Z7456 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1022 88),Z5253,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1863,Z6624,Z1863,Z1863⟩,(R Z2677 u120 120)⟩,⟨⟨Z293,Z4216,Z293,Z293⟩,⟨Z1327,(R (R Z5634 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u45 Z2089 45),Z6857,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3051⟩,⟨⟨Z504,(R (R Z4538 u56 56) u120 120),Z504,Z504⟩,⟨(R u124 Z1454 124),Z6020,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2317 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3460⟩,⟨⟨(R Z718 u80 80),(R (R Z4885 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6312 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z7490,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3715⟩⟩,⟨⟨⟨Z152,Z4055,Z152,Z152⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5342,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1949,(R (R Z6749 u16 16) u80 80),Z1949,Z1949⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u87 Z340 87),Z4262,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1356,(R (R Z5713 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u108 Z2175 108),(R (R Z7053 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3254⟩,⟨⟨Z539,Z4595,Z539,Z539⟩,⟨(R u93 Z1490 93),Z6088,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z7372,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩,⟨⟨Z776,(R (R Z4962 u56 56) u120 120),Z776,Z776⟩,⟨Z1756,(R (R Z6344 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z7718,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3774,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4987 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,Z6378,Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z7746,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z161,Z4074,Z161,Z161⟩,⟨(R Z1118 u24 24),Z5353,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1961,Z6760,Z1961,Z1961⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z357,Z4280,Z357,Z357⟩,⟨Z1365,Z5738,Z1365,Z1365⟩,⟨Z2187,(R (R Z7074 u16 16) u80 80),Z2187,Z2187⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z550,(R (R Z4607 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1495 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7402 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R Z5053 u56 56) u120 120),Z934,Z934⟩,⟨Z1821,Z6502,Z1821,Z1821⟩,(R u49 Z2588 49)⟩,⟨⟨Z193,Z4119,Z193,Z193⟩,⟨(R u87 Z1187 87),Z5389,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u39 Z1990 39),(R (R Z6787 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u62 Z2965 62)⟩,⟨⟨(R u88 Z398 88),Z4434,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1408,(R (R Z5853 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u108 Z2225 108),Z7185,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3353⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4694 u56 56) u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1529 93),Z6192,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7438 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z5172,Z998,Z998⟩,⟨Z1851,Z6578,Z1851,Z1851⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z277,(R (R Z4174 u56 56) u120 120),Z277,Z277⟩,⟨(R u29 Z1261 29),Z5587,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2045,Z6833,Z2045,Z2045⟩,(R Z3023 u60 60)⟩,⟨⟨Z486,Z4511,Z486,Z486⟩,⟨(R Z1437 u60 60),Z5988,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2286 108),Z7266,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3420⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4787,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1592 93),Z6276,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2499 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4026,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,(R (R Z5273 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u109 Z1905 109),Z6668,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2731⟩,⟨⟨Z298,Z4230,Z298,Z298⟩,⟨Z1333,Z5656,Z1333,Z1333⟩,⟨(R u109 Z2121 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z509,Z4562,Z509,Z509⟩,⟨Z1460,(R (R Z6042 u16 16) u80 80),Z1460,Z1460⟩,⟨(R u109 Z2322 109),Z7344,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3488⟩,⟨⟨Z724,Z4910,Z724,Z724⟩,⟨Z1712,(R (R Z6320 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z7582,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,Z5005,Z906,Z906⟩,⟨Z1774,Z6412,Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z7774,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z166,Z4082,Z166,Z166⟩,⟨(R u88 Z1133 88),Z5368,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1968,Z6768,Z1968,Z1968⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z375 u16 16),Z4327,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1380,(R (R Z5757 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2209,(R (R Z7079 u16 16) u80 80),Z2209,Z2209⟩,Z3317⟩,⟨⟨Z560,Z4655,Z560,Z560⟩,⟨(R u29 Z1501 29),Z6128,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,Z5079,Z960,Z960⟩,⟨Z1828,Z6516,Z1828,Z1828⟩,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5411,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u39 Z2000 39),(R (R Z6791 u16 16) u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4454 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z5902,Z1412,Z1412⟩,⟨(R u108 Z2270 108),(R (R Z7192 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3375⟩,⟨⟨Z594,(R (R Z4718 u56 56) u120 120),Z594,Z594⟩,⟨(R Z1552 u126 126),Z6216,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2411 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3978,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,(R (R Z5189 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u108 Z1855 108),Z6592,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨Z285,Z4195,Z285,Z285⟩,⟨(R u93 Z1292 93),Z5603,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2071,Z6842,Z2071,Z2071⟩,(R u124 Z3030 124)⟩,⟨⟨Z495,Z4520,Z495,Z495⟩,⟨(R u124 Z1443 124),Z5998,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2297 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4795 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R (R Z6296 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4034 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1033 88),(R (R Z5299 u56 56) u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1936,Z6696,Z1936,Z1936⟩,Z2744⟩,⟨⟨(R u39 Z309 39),(R (R Z4239 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1343,Z5666,Z1343,Z1343⟩,⟨Z2156,(R (R Z6938 u16 16) u80 80),Z2156,Z2156⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z513,(R (R Z4573 u56 56) u120 120),Z513,Z513⟩,⟨(R (R u29 Z1483 29) u61 61),Z6060,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2326 109),Z7353,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3495⟩,⟨⟨(R Z747 u16 16),Z4932,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1730,(R (R Z6332 u16 16) u80 80),Z1730,Z1730⟩,⟨Z2522,Z7688,Z2522,Z2522⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,Z5016,Z924,Z924⟩,⟨Z1811,Z6428,Z1811,Z1811⟩,(R u113 Z2558 113)⟩,⟨⟨Z180,Z4087,Z180,Z180⟩,⟨Z1140,Z5375,Z1140,Z1140⟩,⟨Z1974,Z6773,Z1974,Z1974⟩,(R u113 Z2927 113)⟩,⟨⟨Z380,(R (R Z4353 u56 56) u120 120),Z380,Z380⟩,⟨Z1388,(R (R Z5785 u56 56) u120 120),Z1388,Z1388⟩,⟨(R Z2214 u44 44),Z7099,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3325⟩,⟨⟨Z564,Z4671,Z564,Z564⟩,⟨(R u29 Z1505 29),Z6146,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,(R (R Z7415 u16 16) u80 80),Z2382,Z2382⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3855,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z979 87),Z5121,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1837,Z6536,Z1837,Z1837⟩,(R u113 Z2612 113)⟩,⟨⟨Z259,Z4152,Z259,Z259⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5450 u56 56) u120 120),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2030,Z6801,Z2030,Z2030⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z447 65),Z4475,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1416,Z5964,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z7197 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3385⟩,⟨⟨Z605,Z4735,Z605,Z605⟩,⟨(R u29 Z1566 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3984,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,(R (R Z5218 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1860,Z6612,Z1860,Z1860⟩,(R u124 Z2668 124)⟩,⟨⟨Z289,Z4211,Z289,Z289⟩,⟨Z1321,(R (R Z5613 u56 56) u120 120),Z1321,Z1321⟩,⟨(R (R Z2081 u103 103) u120 120),Z6850,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 Z3035 124)⟩,⟨⟨Z499,Z4530,Z499,Z499⟩,⟨(R u124 Z1449 124),Z6012,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2313 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3454⟩,⟨⟨(R Z695 u16 16),(R (R Z4855 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6308 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z5318,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,Z6731,Z1945,Z1945⟩,(R Z2757 u56 56)⟩,⟨⟨Z331,Z4252,Z331,Z331⟩,⟨Z1353,(R (R Z5694 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u108 Z2164 108),(R (R Z6944 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z522,Z4587,Z522,Z522⟩,⟨(R u93 Z1487 93),Z6072,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z7362,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3501⟩,⟨⟨(R Z772 u80 80),Z4941,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1749,(R (R Z6340 u16 16) u80 80),Z1749,Z1749⟩,⟨(R u49 Z2526 49),Z7699,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z930,(R (R Z5038 u56 56) u120 120),Z930,Z930⟩,⟨Z1815,Z6444,Z1815,Z1815⟩,(R u49 Z2577 49)⟩,⟨⟨Z189,(R (R Z4106 u56 56) u120 120),Z189,Z189⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5381,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u39 Z1983 39),(R (R Z6782 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2942⟩,⟨⟨Z386,Z4426,Z386,Z386⟩,⟨Z1400,(R (R Z5813 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u108 Z2219 108),Z7158,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3335⟩,⟨⟨Z573,(R (R Z4680 u56 56) u120 120),Z573,Z573⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6172,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2386 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,Z5141,Z991,Z991⟩,⟨Z1847,Z6556,Z1847,Z1847⟩,(R u113 Z2616 113)⟩,⟨⟨Z267,Z4162,Z267,Z267⟩,⟨(R u88 Z1244 88),(R (R Z5490 u56 56) u120 120),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u39 Z2035 39),Z6813,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3015⟩,⟨⟨Z472,Z4495,Z472,Z472⟩,⟨Z1424,Z5974,Z1424,Z1424⟩,⟨(R u108 Z2281 108),Z7240,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3395⟩,⟨⟨(R Z612 u80 80),(R (R Z4764 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1582 93),Z6256,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2472 108),(R (R Z7457 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4008,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R (R Z5254 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u108 Z1864 108),Z6656,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u49 Z2682 49)⟩,⟨⟨Z294,Z4218,Z294,Z294⟩,⟨Z1328,(R (R Z5639 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u45 Z2095 45),Z6861,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u124 Z3080 124)⟩,⟨⟨Z505,(R (R Z4539 u56 56) u120 120),Z505,Z505⟩,⟨(R u124 Z1455 124),Z6024,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2318 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩,⟨⟨(R Z719 u80 80),(R (R Z4890 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6313 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z7495,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3716⟩⟩,⟨⟨⟨Z157,Z4058,Z157,Z157⟩,⟨Z1095,Z5343,Z1095,Z1095⟩,⟨Z1951,Z6754,Z1951,Z1951⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u87 Z343 87),Z4274,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1357,(R (R Z5721 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u108 Z2176 108),(R (R Z7068 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z541,Z4596,Z541,Z541⟩,⟨(R u93 Z1491 93),Z6092,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7383,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4979,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1757,Z6350,Z1757,Z1757⟩,⟨(R u49 Z2530 49),Z7733,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25927 ok25927)
