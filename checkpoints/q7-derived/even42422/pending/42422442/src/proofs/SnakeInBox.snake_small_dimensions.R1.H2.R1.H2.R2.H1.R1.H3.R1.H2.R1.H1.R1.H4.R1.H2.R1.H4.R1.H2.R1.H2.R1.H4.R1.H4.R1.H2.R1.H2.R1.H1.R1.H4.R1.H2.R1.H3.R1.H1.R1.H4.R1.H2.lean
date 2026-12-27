import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s40477 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16980549861) (lf 9002839845076273135624) (lf 90117)) (node (lf 237595) (lf 138549404860432) (lf 8560226089090658467876) (lf 237595)) (node (lf 34638307581975) (lf 7084261376612771282968) (lf 34638307581975) (lf 34638307581975)) (node (lf 15034097868) (lf 9298059833138968330294) (lf 15034097868) (lf 15034097868))) (node (node (lf 1140924421) (lf 3187075) (lf 6789077437138304417806) (lf 1140924421)) (node (lf 1351717) (lf 963859941058854942) (lf 9076843016143592292400) (lf 1351717)) (node (lf 1564827) (lf 7895918118056491204636) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 828747552983023628) (lf 1007709) (lf 1007709))) (node (node (lf 95668115988618) (lf 3375405) (lf 7305658332095684329492) (lf 95668115988618)) (node (lf 59926672416805) (lf 1135017068199903304) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663171) (lf 9297942726354516951070) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 828752501791981604) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 1062940778772611104) (lf 7822122132367603810436)) (node (lf 3288719377) (lf 864785690750451728) (lf 3288719377) (lf 3288719377)) (node (lf 8560226109437932765320) (lf 9298077842039919706156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 5460866824533992112136) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1335443) (lf 2023667) (lf 639588115048153100) (lf 1335443)) (node (lf 103914386137229) (lf 918841536568459288) (lf 8560081975002093977638) (lf 103914386137229)) (node (lf 135802102669463) (lf 7084333434206809341976) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 8265060184905422045248) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 2885804043) (lf 3260681) (lf 6789140487533087719438) (lf 2885804043)) (node (lf 3691372583) (lf 954857689941966892) (lf 9003074058645175894072) (lf 3691372583)) (node (lf 12953559221) (lf 7822203199355556839452) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 882790748645785614) (lf 1810525) (lf 1810525))) (node (node (lf 26940249612301) (lf 3522869) (lf 9076861015148939018260) (lf 26940249612301)) (node (lf 130304007577765) (lf 1135023662652096579) (lf 130304007577765) (lf 130304007577765)) (node (lf 7822338331541218279556) (lf 7527136360068471586846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 936839992360697894) (lf 1876069) (lf 1876069))) (node (node (lf 84023517546408279848181766) (lf 3277175) (lf 1107986671322202144) (lf 84023517546408279848181766)) (node (lf 105564995961004) (lf 819754091852234768) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344237589254090412032012) (lf 7896026214343152943150) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598572) (lf 6493920521460625080328) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 13221568645) (lf 16443580601) (lf 1044912086343483404) (lf 13221568645)) (node (lf 999903581552459918) (lf 878296495806578716) (lf 9002902911963730853926) (lf 999903581552459918)) (node (lf 35737953558553) (lf 7822239225953552613400) (lf 35737953558553) (lf 35737953558553)) (node (lf 5839052823) (lf 7896161338824648720460) (lf 5839052823) (lf 5839052823))) (node (node (lf 42333143932933) (lf 3277077) (lf 8781442890692871716878) (lf 42333143932933)) (node (lf 7046750245) (lf 1008905283517022260) (lf 9003074071839315427408) (lf 7046750245)) (node (lf 4228309023) (lf 7379562406379015110684) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1044920335634071572) (lf 16980353237) (lf 16980353237))) (node (node (lf 10134659219) (lf 3227973) (lf 6789149499130388987926) (lf 10134659219)) (node (lf 61026184060943) (lf 900803493189845008) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 9298113863140357341214) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 891813891691561016) (lf 15906676901) (lf 15906676901))) (node (node (lf 7896026202252887867526) (lf 83567380201488) (lf 8560036937906308562980) (lf 7896026202252887867526)) (node (lf 31339638464533) (lf 918839882200645648) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 9298122879135705120814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944113) (lf 1062924286098145288) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 2617434119) (lf 139104597409980) (lf 8707655913298387664908) (lf 2617434119)) (node (lf 53328528777233) (lf 1008913529384468508) (lf 7674728336952530599984) (lf 53328528777233)) (node (lf 864792845495992472) (lf 8265060162915189489688) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5839167513) (lf 792718755695558664) (lf 5839167513) (lf 5839167513))) (node (node (lf 918828892453707914) (lf 3408159) (lf 792714901499150356) (lf 918828892453707914)) (node (lf 7046897673) (lf 918841539252813888) (lf 7046897673) (lf 7046897673)) (node (lf 4362477601) (lf 8265105201110486532124) (lf 4362477601) (lf 4362477601)) (node (lf 14967038111) (lf 91269867290656) (lf 14967038111) (lf 14967038111))) (node (node (lf 83418980840616371656237074) (lf 3408207) (lf 9002902903167637831702) (lf 83418980840616371656237074)) (node (lf 96218744414351) (lf 1008892084880637968) (lf 96218744414351) (lf 96218744414351)) (node (lf 7047094345) (lf 7527091331768779194412) (lf 7047094345) (lf 7047094345)) (node (lf 15638257831) (lf 1071965573368102982) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759285257) (lf 100066497314832) (lf 8560118002699601379364) (lf 31337759285257)) (node (lf 134702591025301) (lf 1135024762163740688) (lf 134702591025301) (lf 134702591025301)) (node (lf 663625) (lf 7822338320538517733428) (lf 663625) (lf 663625)) (node (lf 16443662547) (lf 8707610875103090622472) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1106053) (lf 16443547829) (lf 8707745983091911983112) (lf 1106053)) (node (lf 1302683) (lf 878287699444989976) (lf 9076734923155465437220) (lf 1302683)) (node (lf 93696104730989123407855638) (lf 7895918115857467949080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 7896161326730020814902) (lf 5839167571) (lf 5839167571))) (node (node (lf 4899151881) (lf 3260675) (lf 738668406630514702) (lf 4899151881)) (node (lf 29140078338053) (lf 1008913529518686238) (lf 7674728341350577111096) (lf 29140078338053)) (node (lf 855787295240175770) (lf 6641602571436743295004) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 104576584825608356753915930) (lf 936825696562053132) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 18143082831885) (lf 3506477) (lf 7674638249566820237332) (lf 18143082831885)) (node (lf 90673421238059478307651620) (lf 963882476215304227) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926090784102505085681668) (lf 7822230222052832739358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 936838892849070116) (lf 1876163) (lf 1876163))) (node (node (lf 7822230220957885309060) (lf 3309923) (lf 891809487940616224) (lf 7822230220957885309060)) (node (lf 3288719377) (lf 963864884028997648) (lf 3288719377) (lf 3288719377)) (node (lf 1663051) (lf 8265105209906579554348) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 639585916024897544) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 872488965) (lf 2023607) (lf 6124985642184786214924) (lf 872488965)) (node (lf 990895282651873420) (lf 963859940656201752) (lf 9076590809066900946982) (lf 990895282651873420)) (node (lf 135801968320663) (lf 9297942723055982067736) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 9298113881832055013440) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 13624254603) (lf 3244301) (lf 8560027918612425900046) (lf 13624254603)) (node (lf 56628540203047) (lf 864786796906020910) (lf 9076689904751377694788) (lf 56628540203047)) (node (lf 12685058221) (lf 6715425576528734748700) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 1044920335231418382) (lf 6510321693) (lf 6510321693))) (node (node (lf 44532435656713) (lf 3473719) (lf 891795194289324054) (lf 44532435656713)) (node (lf 103915460010125) (lf 1135024764781297750) (lf 103915460010125) (lf 103915460010125)) (node (lf 1630279) (lf 9298023791147809767454) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1098969578946330662) (lf 7047258149) (lf 7047258149))) (node (node (lf 87421443301511) (lf 3187075) (lf 1062957271447273504) (lf 87421443301511)) (node (lf 12886352044) (lf 954862082686615568) (lf 12886352044) (lf 12886352044)) (node (lf 114912724082885) (lf 7822284274044454305838) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 9002677715489687502856) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 11074183301) (lf 135256306679992) (lf 6789140486433576091660) (lf 11074183301)) (node (lf 35736342749213) (lf 864776894657355804) (lf 9003056034351061729318) (lf 35736342749213)) (node (lf 3825639449) (lf 7379562404179991855128) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038389123694614) (lf 9298122895628379537484) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 81000834017446539126980612) (lf 3227927) (lf 7674737325460087685134) (lf 81000834017446539126980612)) (node (lf 3825524745) (lf 864791188308672547) (lf 9076870070726705397868) (lf 3825524745)) (node (lf 12953575583) (lf 8265006121918684200988) (lf 12953575583) (lf 12953575583)) (node (lf 16980353181) (lf 738675561106538518) (lf 16980353181) (lf 16980353181))) (node (node (lf 14161436819) (lf 3162439) (lf 8560081966206000955414) (lf 14161436819)) (node (lf 91277957943850287122169894) (lf 1008889885857349648) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 40136939708425) (lf 6715398563727063498796) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 1062950677531951160) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 18143619768341) (lf 107212852920336) (lf 6789194542823244169252) (lf 18143619768341)) (node (lf 93089501971846011145191444) (lf 1135012667535654928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747471) (lf 7527091336166825705524) (lf 7449747471) (lf 7449747471)) (node (lf 893033) (lf 7231862342004387381256) (lf 893033) (lf 893033)))) (node (node (node (lf 10134560903) (lf 16577847519) (lf 8560181039900245147660) (lf 10134560903)) (node (lf 53330676293657) (lf 774708756708950046) (lf 9076680886557006659632) (lf 53330676293657)) (node (lf 516147) (lf 9298113859841822457880) (lf 516147) (lf 516147)) (node (lf 6510256201) (lf 936833943771676680) (lf 6510256201) (lf 6510256201))) (node (node (lf 25839664226315) (lf 3522847) (lf 1098959680723746836) (lf 25839664226315)) (node (lf 3154485291) (lf 963875884313002048) (lf 3154485291) (lf 3154485291)) (node (lf 869299194305118384) (lf 7527046288075924013086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 794705) (lf 101165472088096) (lf 794705) (lf 794705))) (node (node (lf 99516071190675) (lf 3473751) (lf 792723697592205344) (lf 99516071190675)) (node (lf 131404458746023) (lf 810734797835190288) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455614661) (lf 7379562415175108132908) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 1062963871671484496) (lf 16577781959) (lf 16577781959))) (node (node (lf 3825475609) (lf 107215269134352) (lf 7305793448880598712356) (lf 3825475609)) (node (lf 6936804533563976614036) (lf 6420169582758764707864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663569) (lf 7896161325630509187124) (lf 663569) (lf 663569)) (node (lf 16309182643) (lf 7305703361494888349704) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1597573) (lf 9298262528114529304756) (lf 8707754990291166740488) (lf 1597573)) (node (lf 18143888187405) (lf 810737553325326360) (lf 8781713118765142343716) (lf 18143888187405)) (node (lf 101717107957927) (lf 7084324427007554584600) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 9298167919530025418806) (lf 14430134419) (lf 14430134419))) (node (node (lf 83572078723204) (lf 3326211) (lf 936826793187606542) (lf 83572078723204)) (node (lf 125906229502117) (lf 783720904101576748) (lf 8560181064089500958776) (lf 125906229502117)) (node (lf 4362575901) (lf 7822194192156302082076) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 1107970729880502284) (lf 1810587) (lf 1810587))) (node (node (lf 26939175854089) (lf 3457327) (lf 7305739396888977145876) (lf 26939175854089)) (node (lf 97318390292645) (lf 1135019264605519939) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111747322053) (lf 7084369466302363254814) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 1071946881670430756) (lf 1892547) (lf 1892547))) (node (node (lf 47830836387863) (lf 3457393) (lf 1071953475719790624) (lf 47830836387863)) (node (lf 35737416605713) (lf 819750793317302288) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758980235) (lf 7084360467899201519662) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 7231763262812585050120) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 1409392645) (lf 16577880279) (lf 675616912067182604) (lf 1409392645)) (node (lf 86440483642843358226989070) (lf 1008913529116033048) (lf 8560118003799113007142) (lf 86440483642843358226989070)) (node (lf 9076626847213796245654) (lf 7527082313574408159256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098995421161226388) (lf 7822338331533634011208) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 1155085) (lf 3375377) (lf 6494001589552452780046) (lf 1155085)) (node (lf 819750800901554310) (lf 954870335063883822) (lf 9003083072441500418116) (lf 819750800901554310)) (node (lf 16980091053) (lf 7896017197248293535772) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 675621316220600340) (lf 8389369933) (lf 8389369933))) (node (node (lf 82209907356971112272592904) (lf 3506491) (lf 1107967979624333334) (lf 82209907356971112272592904)) (node (lf 8707709976289488486564) (lf 1135030264486920288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127008023060679) (lf 8265042151815214858270) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 936845489918836784) (lf 7852564517) (lf 7852564517))) (node (node (lf 118207768879239) (lf 3416479) (lf 1107994367903711264) (lf 118207768879239)) (node (lf 12148170899) (lf 864791188308672528) (lf 12148170899) (lf 12148170899)) (node (lf 130306960662733) (lf 7896107279136445759534) (lf 130306960662733) (lf 130306960662733)) (node (lf 909359) (lf 8559964864919107715080) (lf 909359) (lf 909359)))) (node (node (node (lf 1105927) (lf 1007731) (lf 8781388846397831544844) (lf 1105927)) (node (lf 53328528793625) (lf 918820090991370268) (lf 7231952435987167510576) (lf 53328528793625)) (node (lf 12416639157) (lf 8265006119719660945432) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 9298167937122211463254) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 112711552835723) (lf 3424537) (lf 9076861011850404134926) (lf 112711552835723)) (node (lf 3288637449) (lf 1008906383028650038) (lf 3288637449) (lf 3288637449)) (node (lf 1564855) (lf 9298059818845317169180) (lf 1564855) (lf 1564855)) (node (lf 6510338079) (lf 828747553654112278) (lf 6510338079) (lf 6510338079))) (node (node (lf 29139004465171) (lf 3293511) (lf 7231952421693516349462) (lf 29139004465171)) (node (lf 97318524510375) (lf 783712100156669968) (lf 97318524510375) (lf 97318524510375)) (node (lf 7047028807) (lf 9297942734051098345516) (lf 7047028807) (lf 7047028807)) (node (lf 7986864231) (lf 936856485035114564) (lf 7986864231) (lf 7986864231))) (node (node (lf 18143619768329) (lf 107212987154448) (lf 8560081973902582349860) (lf 18143619768329)) (node (lf 101716973740197) (lf 954875276826345488) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920481182422974478) (lf 7527136372163099492404) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 860209) (lf 8707601867903835865096) (lf 860209) (lf 860209)))) (node (node (node (lf 11208351879) (lf 16510599358) (lf 8707908114877520871436) (lf 11208351879)) (node (lf 87046201075363972785569808) (lf 864777994370547742) (lf 9002902917461288992816) (lf 87046201075363972785569808)) (node (lf 1007659) (lf 6346391615862070296604) (lf 1007659) (lf 1007659)) (node (lf 1549291054145634376) (lf 1098963530357309448) (lf 1549291054145634376) (lf 1549291054145634376))) (node (node (lf 3154255887) (lf 3211559) (lf 7305649324896429572116) (lf 3154255887)) (node (lf 11745468587) (lf 1008913531800387648) (lf 11745468587) (lf 11745468587)) (node (lf 106115624272048) (lf 9297933719155262193694) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095056) (lf 114359611818016) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 99516339658901) (lf 3277145) (lf 936838887815544864) (lf 99516339658901)) (node (lf 8781505959783715651726) (lf 918821190502694928) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614601) (lf 8265006130714777223212) (lf 114912455614601) (lf 114912455614601)) (node (lf 860233) (lf 1099005862830047336) (lf 860233) (lf 860233))) (node (node (lf 101715094462613) (lf 112163272884240) (lf 8781532974780047196196) (lf 101715094462613)) (node (lf 9002857884217955877012) (lf 7379400274593406222360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 9298122882434240004148) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724936101522781798484) (lf 9002803816279254106120) (lf 13724936101522781798484) (lf 13724936101522781798484))))) (node (node (node (node (lf 1597575) (lf 1684411689229533238) (lf 9003056017858387312648) (lf 1597575)) (node (lf 85837127537679366701088780) (lf 900809545872900120) (lf 6789194543922755797030) (lf 85837127537679366701088780)) (node (lf 105015777091735) (lf 8264916047727113371672) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135158293) (lf 8265042170506912530496) (lf 64327135158293) (lf 64327135158293))) (node (node (lf 109961364447366) (lf 3514795) (lf 1098956382188863502) (lf 109961364447366)) (node (lf 1026915284114751620) (lf 864785690951942188) (lf 8707800052675719594040) (lf 1026915284114751620)) (node (lf 8389107765) (lf 6641611578635998052380) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715))) (node (node (lf 44533509398543) (lf 3391797) (lf 8560181044298291658772) (lf 44533509398543)) (node (lf 130303739125925) (lf 963886874261880899) (lf 130303739125925) (lf 130303739125925)) (node (lf 125907571875973) (lf 7896026205547059920926) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 792724804284579878) (lf 1925283) (lf 1925283))) (node (node (lf 47832447049751) (lf 3309941) (lf 891813885987192864) (lf 47832447049751)) (node (lf 532529) (lf 954858784151683088) (lf 532529) (lf 532529)) (node (lf 44535388872717) (lf 9297969756748374245422) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 5534689829625983565832) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 4630814725) (lf 16577650871) (lf 747674506507845644) (lf 4630814725)) (node (lf 86441664369572064459407374) (lf 734173611149213724) (lf 8707745999584586399782) (lf 86441664369572064459407374)) (node (lf 35737953558581) (lf 9297969744653746339864) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839151175) (lf 9298113886230101524552) (lf 5839151175) (lf 5839151175))) (node (node (lf 15944059559941) (lf 3490065) (lf 6789194530728616263694) (lf 15944059559941)) (node (lf 8486322024707295297670) (lf 864790095440904244) (lf 9003074066341757288518) (lf 8486322024707295297670)) (node (lf 4362592311) (lf 7527091322972686172188) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 792718756500865044) (lf 15101305037) (lf 15101305037))) (node (node (lf 1204243) (lf 3473729) (lf 8560027923010472411158) (lf 1204243)) (node (lf 8707709976289488437388) (lf 783709901133381648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 963880284776317062) (lf 8265060166213724373022) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 1071953478740197424) (lf 15638241477) (lf 15638241477))) (node (node (lf 118209782210711) (lf 3539325) (lf 6494001601647080685604) (lf 118209782210711)) (node (lf 8929043885775664726162) (lf 963870381587218448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 8265060175009817395246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 792708304429383688) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 4764803079) (lf 8389566557) (lf 7231916387398939181068) (lf 4764803079)) (node (lf 18143888220177) (lf 954870333855924252) (lf 8707691961886615994416) (lf 18143888220177)) (node (lf 106115288703129) (lf 8265042148516679974936) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553853078) (lf 698140414741495816) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 112711552966797) (lf 3473693) (lf 7231799298206673846292) (lf 112711552966797)) (node (lf 7046733833) (lf 900825483422752832) (lf 7046733833) (lf 7046733833)) (node (lf 1581121) (lf 9298077833243826683932) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 1062934734277804054) (lf 15101321431) (lf 15101321431))) (node (node (lf 46732801155093) (lf 3457357) (lf 9002839852772854530070) (lf 46732801155093)) (node (lf 97318524477583) (lf 900805692213133328) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874309) (lf 7822230229749414133804) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1107993270875504708) (lf 6912794663) (lf 6912794663))) (node (node (lf 3825410071) (lf 95668450738192) (lf 9076590807967389319204) (lf 3825410071)) (node (lf 103916265447589) (lf 963886874261880848) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 9298023803242437673012) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 7231871349203642138632) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13356032135) (lf 1024065) (lf 675618011578810382) (lf 13356032135)) (node (lf 1351843) (lf 918821190502998046) (lf 9002947953457562779696) (lf 1351843)) (node (lf 1548459) (lf 7084261378811794538524) (lf 1548459) (lf 1548459)) (node (lf 1549291054145536024) (lf 85221546655756) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 96217938911367) (lf 3408169) (lf 8781388850795878055956) (lf 96217938911367)) (node (lf 15772016811) (lf 918844280247222307) (lf 15772016811) (lf 15772016811)) (node (lf 614467) (lf 7527055295275178770462) (lf 614467) (lf 614467)) (node (lf 15101296848) (lf 134150821412896) (lf 15101296848) (lf 15101296848))) (node (node (lf 117110136316053) (lf 3391835) (lf 792724797103849504) (lf 117110136316053)) (node (lf 35737416622125) (lf 1134993975837704208) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595131529) (lf 9298059827641410191404) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 1108015261108060268) (lf 1925227) (lf 1925227))) (node (node (lf 101165338640532) (lf 117660831105040) (lf 8707755005684329529380) (lf 101165338640532)) (node (lf 31339772698647) (lf 8264843990133075312664) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510223377) (lf 7896071254737473241142) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101521842143284) (lf 7674674271766769500168) (lf 13724936101521842143284) (lf 13724936101521842143284)))))) (node (node (node (node (node (lf 155653) (lf 16980549845) (lf 7305793433487435923464) (lf 155653)) (node (lf 253979) (lf 138546787147792) (lf 8707800041680603316260) (lf 253979)) (node (lf 65424633159703) (lf 7379409281792660979736) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034097864) (lf 7822338321638029361206) (lf 15034097864) (lf 15034097864))) (node (node (lf 1677860873) (lf 3195139) (lf 7674521152677973508110) (lf 1677860873)) (node (lf 3557138469) (lf 963857187447791646) (lf 8781713125362212110384) (lf 3557138469)) (node (lf 1466539) (lf 8264852999531353325596) (lf 1466539) (lf 1466539)) (node (lf 778315) (lf 882790748511567884) (lf 778315) (lf 778315))) (node (node (lf 95668115988614) (lf 3391789) (lf 9002758786880050085908) (lf 95668115988614)) (node (lf 59926672416781) (lf 1135017070347386952) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728707) (lf 7084360459103108497438) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 882795697320525860) (lf 1892581) (lf 1892581))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 1098969576328445984) (lf 7822230220957885309074)) (node (lf 401455) (lf 900814488306286608) (lf 401455) (lf 401455)) (node (lf 1044945627757707400) (lf 7896161321232462676012) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 630578716770140168) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1597587) (lf 16577880247) (lf 6051171644292049518604) (lf 1597587)) (node (lf 846763051944411276) (lf 954852741401444376) (lf 8707655927592038826022) (lf 846763051944411276)) (node (lf 100617327796375) (lf 7527055291976643887128) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 9298077853035035983936) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 5033287691) (lf 3326217) (lf 7231862345302922264590) (lf 5033287691)) (node (lf 3154436103) (lf 1008900885470511148) (lf 9076861034940148318264) (lf 3154436103)) (node (lf 12953559213) (lf 7895990175650529263644) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 891797947900542990) (lf 6510321749) (lf 6510321749))) (node (node (lf 44532435656717) (lf 3359031) (lf 738672804677025814) (lf 44532435656717)) (node (lf 103915728511117) (lf 1135023667417153620) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412634141899923931268) (lf 7822284265248361283614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1044926383417786406) (lf 7315726437) (lf 7315726437))) (node (node (lf 87421443301523) (lf 3309943) (lf 891820483057057824) (lf 87421443301523)) (node (lf 11879694508) (lf 864790088797028368) (lf 11879694508) (lf 11879694508)) (node (lf 100344827885064449117683724) (lf 8264961095818015064110) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 6789068426640514777096) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 10000375941) (lf 16510779624) (lf 1062926485121400844) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 783715955829489692) (lf 8707800042780114944038) (lf 8191210140077751713934)) (node (lf 3825655833) (lf 7896026202248525037592) (lf 3825655833) (lf 3825655833)) (node (lf 7986667543) (lf 8265096220299510841420) (lf 7986667543) (lf 7986667543))) (node (node (lf 42334217805837) (lf 3326229) (lf 7674674275065304383502) (lf 42334217805837)) (node (lf 3825606695) (lf 1008913530995081268) (lf 9076861048134287851600) (lf 3825606695)) (node (lf 4228243487) (lf 7527136358968959959068) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1062934734143586324) (lf 14832803997) (lf 14832803997))) (node (node (lf 12013707411) (lf 3260741) (lf 6789194535126662774806) (lf 12013707411)) (node (lf 25841409253391) (lf 918817891967762448) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453701) (lf 8265105202209998159902) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 936849887965347896) (lf 16443547845) (lf 16443547845))) (node (node (lf 7896026205551489900678) (lf 107212584452112) (lf 8707610890496253411364) (lf 7896026205551489900678)) (node (lf 64325255864357) (lf 954868679756480528) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 9298167915131978907694) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909393) (lf 6125057697579801018376) (lf 909393) (lf 909393)))) (node (node (node (lf 4764917767) (lf 139104597278908) (lf 9002803818478277361676) (lf 4764917767)) (node (lf 53330676293661) (lf 1134996726765027356) (lf 8560172052492199690288) (lf 53330676293661)) (node (lf 516157) (lf 9298077831044803428376) (lf 516157) (lf 516157)) (node (lf 6510272585) (lf 828747552714588168) (lf 6510272585) (lf 6510272585))) (node (node (lf 7527046286980775231620) (lf 3440927) (lf 828743699054985236) (lf 7527046286980775231620)) (node (lf 10920940896786848202760) (lf 954868685058244672) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 96716463925156082222497824) (lf 9298122869240100470812) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1826975) (lf 96760244731931) (lf 1826975) (lf 1826975))) (node (node (lf 83418980840614172431630340) (lf 3457359) (lf 9076861016248450646038) (lf 83418980840614172431630340)) (node (lf 131403384971431) (lf 1134992876326060048) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436416009) (lf 7822239236948668891180) (lf 5436416009) (lf 5436416009)) (node (lf 16577847527) (lf 1098987171132375110) (lf 16577847527) (lf 16577847527))) (node (node (lf 1677893641) (lf 105557411520528) (lf 8707691955289546227748) (lf 1677893641)) (node (lf 103915996881045) (lf 1135030259721961488) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436416017) (lf 7896125296833490157620) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 9002758780282980319240) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1138821) (lf 16443416757) (lf 9002893888271801679880) (lf 1138821)) (node (lf 1269907) (lf 734173610880778264) (lf 8707908128071660404772) (lf 1269907)) (node (lf 93696104703966975552176150) (lf 8264852997332330070040) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430150867) (lf 9298113876334496874550) (lf 14430150867) (lf 14430150867))) (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 747675606019473422) (lf 79791760533807327459983364)) (node (lf 55528894341157) (lf 1134996726899245086) (lf 8707746009480191049784) (lf 55528894341157)) (node (lf 1548349) (lf 6715389547731715719196) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 1044920335097200652) (lf 1827037) (lf 1827037))) (node (node (lf 26939175854093) (lf 3359023) (lf 8560081965106489327636) (lf 26939175854093)) (node (lf 90673421184014633310388236) (lf 963882476215304259) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681079912863791333380) (lf 7896017198347805163550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 936838890701586468) (lf 1876131) (lf 1876131))) (node (node (lf 1237015) (lf 3285391) (lf 936845484885409824) (lf 1237015)) (node (lf 4362477613) (lf 1008900880973791248) (lf 4362477613) (lf 4362477613)) (node (lf 630859) (lf 9298122878036193493036) (lf 630859) (lf 630859)) (node (lf 8389500973) (lf 6051171642093026263048) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 1409359877) (lf 16577781975) (lf 7231790286609372577804) (lf 1409359877)) (node (lf 8117414155484147122316) (lf 963853888912908312) (lf 7231952430489609371686) (lf 8117414155484147122316)) (node (lf 7010591510958326464662) (lf 6715425574329711493144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 8265105220901695832128) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 11476787339) (lf 3260685) (lf 8781388847497343172622) (lf 11476787339)) (node (lf 88859811120685952352403462) (lf 864786790463569966) (lf 8560226106682844512324) (lf 88859811120685952352403462)) (node (lf 12685058205) (lf 7084360458003596869660) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1062934733740933134) (lf 6241820749) (lf 6241820749))) (node (node (lf 44533509398537) (lf 3359035) (lf 936831191234117654) (lf 44533509398537)) (node (lf 130303739076749) (lf 1135024762163740739) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839069255) (lf 7527172388865490616350) (lf 5839069255) (lf 5839069255)) (node (lf 7852630117) (lf 828759098861748272) (lf 7852630117) (lf 7852630117))) (node (node (lf 100615985504407) (lf 3219847) (lf 1098986069003108384) (lf 100615985504407)) (node (lf 1466419) (lf 963869282075574288) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 7896071250339426730030) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 675614713043927048) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13221666949) (lf 16510681272) (lf 7305649320498383061004) (lf 13221666949)) (node (lf 53328528793629) (lf 864780749122306076) (lf 8781713119864653971494) (lf 53328528793629)) (node (lf 4362543129) (lf 7527136356769936703512) (lf 4362543129) (lf 4362543129)) (node (lf 135804116164759) (lf 9298167931624653324364) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 81000834017453136398098436) (lf 3277079) (lf 8781587005880947834894) (lf 81000834017453136398098436)) (node (lf 7046897703) (lf 864791194952532022) (lf 9076897092324469669996) (lf 7046897703)) (node (lf 1581247) (lf 9298023790048298139676) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 747680004065943574) (lf 1826911) (lf 1826911))) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 8707655918795945803798) (lf 7748434236364146507923)) (node (lf 91277957880799342247591950) (lf 1134990677302771728) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436416071) (lf 7084333445201925619756) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 1071957876786708536) (lf 1892455) (lf 1892455))) (node (node (lf 13745439023113) (lf 86863767650320) (lf 7231916400593078714404) (lf 13745439023113)) (node (lf 93091568025198314593337380) (lf 963880277192015888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449665551) (lf 8264961099116549947444) (lf 7449665551) (lf 7449665551)) (node (lf 893009) (lf 7305649318299359805448) (lf 893009) (lf 893009)))) (node (node (node (lf 11208302727) (lf 16577847487) (lf 8707754992490189996044) (lf 11208302727)) (node (lf 53330676293649) (lf 783713201077731358) (lf 7674737344151785357360) (lf 53330676293649)) (node (lf 516139) (lf 8265105198911463276568) (lf 516139) (lf 516139)) (node (lf 6510256153) (lf 1044920334828765192) (lf 6510256153) (lf 6510256153))) (node (node (lf 25839664226311) (lf 3244321) (lf 6125057704176870785044) (lf 25839664226311)) (node (lf 3154468875) (lf 963875879145463872) (lf 3154468875) (lf 3154468875)) (node (lf 869299194305118384) (lf 7822194193255813709854) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510223393) (lf 107762541953056) (lf 6510223393) (lf 6510223393))) (node (node (lf 117108257235091) (lf 3178841) (lf 828752495148040224) (lf 117108257235091)) (node (lf 131403384938639) (lf 819741997224149008) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147973) (lf 7527136367765052981292) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1071971070926241872) (lf 16577781927) (lf 16577781927))) (node (node (lf 3825410057) (lf 112155286593552) (lf 7674728330355460833316) (lf 3825410057)) (node (lf 9002857885867424759972) (lf 6641530511643681980440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 8265096207105371308084) (lf 5436448841) (lf 5436448841)) (node (lf 1108019665060905138) (lf 7674638242969750470664) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1138823) (lf 2023543) (lf 9002902895471056437256) (lf 1138823)) (node (lf 33537319477269) (lf 819744752580083736) (lf 9003074047650059616292) (lf 33537319477269)) (node (lf 101717107957911) (lf 7379472332187444281368) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 7527172407557188288576) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 900803497552822404) (lf 3350935) (lf 1044913185855111182) (lf 900803497552822404)) (node (lf 125905692565637) (lf 810742501865848876) (lf 8707755016679445807160) (lf 125905692565637)) (node (lf 8389140541) (lf 7895981168451274506268) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 698139315632504846) (lf 1827027) (lf 1827027))) (node (node (lf 44531361898505) (lf 3506479) (lf 8560117993903508357140) (lf 44531361898505)) (node (lf 97318390292621) (lf 1135019269370642508) (lf 97318390292621) (lf 97318390292621)) (node (lf 125907840344261) (lf 7379517371482252951582) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1098968479434702884) (lf 1892515) (lf 1892515))) (node (node (lf 47832447000599) (lf 3482023) (lf 1098975073886666784) (lf 47832447000599)) (node (lf 4362477613) (lf 864786790262095888) (lf 4362477613) (lf 4362477613)) (node (lf 1053954476615417994) (lf 7527082325669036064814) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 8559928836122088685576) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 2483134469) (lf 16577880247) (lf 6051207673089068548108) (lf 2483134469)) (node (lf 86441664234464075638292494) (lf 1134996726496591896) (lf 8707691956389057855526) (lf 86441664234464075638292494)) (node (lf 9076653869361651826838) (lf 7822230218754297856024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 9298077857433082495048) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 15944059559947) (lf 3408145) (lf 6789149494732342476814) (lf 15944059559947)) (node (lf 1035927981531652258) (lf 1008913530592428078) (lf 8560226107782356140102) (lf 1035927981531652258)) (node (lf 16980091037) (lf 8264952078723155656732) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 85222083526676) (lf 6241755165) (lf 6241755165))) (node (node (lf 82209907429036952849072140) (lf 3350935) (lf 6493992586751244533782) (lf 82209907429036952849072140)) (node (lf 8707655931444491223180) (lf 702645106632753168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118210990497927) (lf 9298059819944828796958) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 936845487771353136) (lf 6778560549) (lf 6778560549))) (node (node (lf 118209782161559) (lf 3441021) (lf 1044949469739221024) (lf 118209782161559)) (node (lf 16308936883) (lf 900819985864507408) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 9298059828740921819182) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 8707538817509052563464) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1006706695) (lf 1007723) (lf 6494001588452941152268) (lf 1006706695)) (node (lf 35736342749201) (lf 918841536836894748) (lf 7305739412282139934768) (lf 35736342749201)) (node (lf 106115288719513) (lf 9298023787849274884120) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917328870719638) (lf 698134917183275016) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 95118293049477) (lf 3375389) (lf 675621310113693716) (lf 95118293049477)) (node (lf 7046832165) (lf 1008913531129298998) (lf 7046832165) (lf 7046832165)) (node (lf 12819226783) (lf 7822338307344378200092) (lf 12819226783) (lf 12819226783)) (node (lf 778327) (lf 882790749182656534) (lf 778327) (lf 778327))) (node (node (lf 46731190509587) (lf 3342663) (lf 7305739397988488773654) (lf 46731190509587)) (node (lf 97318524510351) (lf 810733698323546128) (lf 97318524510351) (lf 97318524510351)) (node (lf 4899528713) (lf 6715425585324827770924) (lf 4899528713) (lf 4899528713)) (node (lf 7449927751) (lf 1044942876092203076) (lf 7449927751) (lf 7449927751))) (node (node (lf 2214797335) (lf 94568939094032) (lf 8707655926492527198244) (lf 2214797335)) (node (lf 101716973740181) (lf 963882476215304208) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920488879407054862) (lf 7822284277342989189172) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7047094321) (lf 9002749773083725561864) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 13355835527) (lf 15973728446) (lf 9076861010750892507148) (lf 13355835527)) (node (lf 303139) (lf 878307491057238046) (lf 9076689893756261417008) (lf 303139)) (node (lf 94905178124558540946620442) (lf 6420178592157042720796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12691792315561036808216) (lf 1107970729612066824) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 3154370575) (lf 3227943) (lf 7674584206371291693076) (lf 3154370575)) (node (lf 11611234443) (lf 1135012670153392192) (lf 11611234443) (lf 11611234443)) (node (lf 106115490054320) (lf 6715398556030482104350) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101313244) (lf 127553751547936) (lf 15101313244) (lf 15101313244))) (node (node (lf 117108525703317) (lf 3293529) (lf 1044925280483049504) (lf 117108525703317)) (node (lf 8781505959233624260750) (lf 954849988058529808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595147913) (lf 9298023798844391161900) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 1108013062084804712) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715094462601) (lf 116561319460880) (lf 9002893903664964468772) (lf 101715094462601)) (node (lf 9002857885867424645268) (lf 7526974227183351070744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448785) (lf 9298167918430513791028) (lf 5436448785) (lf 5436448785)) (node (lf 13724936101522781798452) (lf 9076590792574226530312) (lf 13724936101522781798452) (lf 13724936101522781798452))))) (node (node (node (node (lf 1204363) (lf 13798700558169410289718) (lf 9003074032256896827400) (lf 1204363)) (node (lf 85837127663781805736280084) (lf 900827138058944536) (lf 7231916401692590342182) (lf 85837127663781805736280084)) (node (lf 135802505339063) (lf 9297933715856727310360) (lf 135802505339063) (lf 135802505339063)) (node (lf 7852433477) (lf 9298059838636526469184) (lf 7852433477) (lf 7852433477))) (node (node (lf 109961364447364) (lf 3547567) (lf 1107963581577822222) (lf 109961364447364)) (node (lf 1026919682161262724) (lf 878307491996762156) (lf 9002947957855609290808) (lf 1026919682161262724)) (node (lf 4094009373) (lf 6715398554930970476572) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 747682759824424974) (lf 1728667) (lf 1728667))) (node (node (lf 18143082815497) (lf 3424565) (lf 8707754996888236507156) (lf 18143082815497)) (node (lf 130303739125901) (lf 963886881576763476) (lf 130303739125901) (lf 130303739125901)) (node (lf 125908377247941) (lf 8264961087021922041886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 828753601303609382) (lf 1990851) (lf 1990851))) (node (node (lf 84022336846697872777953286) (lf 3162487) (lf 936849882931986464) (lf 84022336846697872777953286)) (node (lf 401425) (lf 963865983540641808) (lf 401425) (lf 401425)) (node (lf 59928820162573) (lf 7084369475098456277038) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 666607513789169672) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 9463472261) (lf 16577896681) (lf 792710503452639244) (lf 9463472261)) (node (lf 855771350710796430) (lf 711654507528044572) (lf 9002893904764476096550) (lf 855771350710796430)) (node (lf 3825655861) (lf 7084369463003828371480) (lf 3825655861) (lf 3825655861)) (node (lf 5839151127) (lf 8265105225299742343240) (lf 5839151127) (lf 5839151127))) (node (node (lf 24740957921293) (lf 3522833) (lf 7674638246268285353998) (lf 24740957921293)) (node (lf 3288653861) (lf 864790088998453300) (lf 9076861042636729712710) (lf 3288653861)) (node (lf 4362592303) (lf 7896026204447548293148) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 828747553519894548) (lf 16980386013) (lf 16980386013))) (node (node (lf 1543675923) (lf 3547567) (lf 8707601875600417259542) (lf 1543675923)) (node (lf 1433647) (lf 810731499300257808) (lf 1433647) (lf 1433647)) (node (lf 1035937878814244998) (lf 9298077834343338311710) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241445) (lf 1098975076504469552) (lf 15638241445) (lf 15638241445))) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6789149506826970382372) (lf 6715326495144419672198)) (node (lf 1482805) (lf 1008906378532012048) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 9298077843139431333934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 828737101985218568) (lf 909421) (lf 909421)))) (node (node (node (lf 1543626759) (lf 114852565098911132447113276) (lf 7305703363693911605260) (lf 1543626759)) (node (lf 35736342732825) (lf 963856087936163868) (lf 9002839867066505691184) (lf 35736342732825)) (node (lf 12953526453) (lf 9298059816646293913624) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 85221278220296) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 774704907278172292) (lf 3490077) (lf 8707538824106122330132) (lf 774704907278172292)) (node (lf 3825606665) (lf 900827140743299136) (lf 3825606665) (lf 3825606665)) (node (lf 35737953509409) (lf 7896161312436369653788) (lf 35737953509409) (lf 35737953509409)) (node (lf 1843423) (lf 1071941933532561430) (lf 1843423) (lf 1843423))) (node (node (lf 29139004465157) (lf 3490125) (lf 9076626829067826954262) (lf 29139004465157)) (node (lf 131403519221927) (lf 918820090991050768) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047028805) (lf 7896017206044386557996) (lf 7047028805) (lf 7047028805)) (node (lf 16040927463) (lf 936857584546742342) (lf 16040927463) (lf 16040927463))) (node (node (lf 18143619751945) (lf 107214061027344) (lf 7231952429390097743908) (lf 18143619751945)) (node (lf 103916265447573) (lf 1008922871206674448) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223437) (lf 7527172400960118521908) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 7305658325498614562824) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 7305658333200028598407) (lf 8389402689) (lf 6051207674188580175886) (lf 7305658333200028598407)) (node (lf 1368227) (lf 918841536971112478) (lf 8707908134668730171440) (lf 1368227)) (node (lf 1548443) (lf 7379409283991684235292) (lf 1548443) (lf 1548443)) (node (lf 1549291054011318296) (lf 738675560435449868) (lf 1549291054011318296) (lf 1549291054011318296))) (node (node (lf 783713206178758790) (lf 3424553) (lf 9002749779680795328532) (lf 783713206178758790)) (node (lf 8633859947400709554314) (lf 918844288233209928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680003) (lf 7822203200455068467230) (lf 680003) (lf 680003)) (node (lf 843877) (lf 135250333057056) (lf 843877) (lf 843877))) (node (node (lf 99516339626117) (lf 3473755) (lf 828753594659684384) (lf 99516339626117)) (node (lf 26941189365777) (lf 783720896249823248) (lf 26941189365777) (lf 26941189365777)) (node (lf 128107132035209) (lf 7822338316140471222316) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1099009161364930670) (lf 7449976939) (lf 7449976939))) (node (node (lf 828746454143238280) (lf 123156241842192) (lf 8781541981979301953572) (lf 828746454143238280)) (node (lf 65424767508519) (lf 9297861658262689251352) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 8265006136212335362102) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549875) (lf 8560117987306438590472) (lf 16980549875) (lf 16980549875)))))) (node (node (node (node (node (lf 155659) (lf 16980549813) (lf 7674728314962298044424) (lf 155659)) (node (lf 221203) (lf 138551552344080) (lf 8781587017975575740452) (lf 221203)) (node (lf 93694038668630720082395158) (lf 7526983234382605828120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159329734856) (lf 7896125297933001785398) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 40133852274697) (lf 3219847) (lf 8707538820807587446798) (lf 40133852274697)) (node (lf 3020201989) (lf 963877533244899358) (lf 9076861030542101807152) (lf 3020201989)) (node (lf 1466523) (lf 9297870667660967264284) (lf 1466523) (lf 1466523)) (node (lf 1007711) (lf 891797947766325260) (lf 1007711) (lf 1007711))) (node (node (lf 783713206178758790) (lf 3440941) (lf 6789194534027151147028) (lf 783713206178758790)) (node (lf 59926403915789) (lf 954875282128011340) (lf 59926403915789) (lf 59926403915789)) (node (lf 1613893) (lf 7379508364282998194206) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 891802896575283236) (lf 1925349) (lf 1925349))) (node (node (lf 7822230218758660702340) (lf 3162467) (lf 828759092217905184) (lf 7822230218758660702340)) (node (lf 35737416622097) (lf 918828887084204048) (lf 35737416622097) (lf 35737416622097)) (node (lf 1044949476249747592) (lf 8265096202707324796972) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071986469458493610) (lf 6493884492663606050824) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 7158066364012550996100) (lf 2023655) (lf 8707502790911056789516) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 954846689523949592) (lf 8781442903887011250214) (lf 990878240020267148)) (node (lf 135801968418967) (lf 7895990173451506008088) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 7896161332227578953792) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 9597722763) (lf 3178765) (lf 7305649321597894688782) (lf 9597722763)) (node (lf 6912598055) (lf 1008913530458210348) (lf 8560181070686570725444) (lf 6912598055)) (node (lf 12953559197) (lf 8264925057125391384604) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 936833944174329870) (lf 6510321741) (lf 6510321741))) (node (node (lf 44533509398541) (lf 3408183) (lf 792716001010778134) (lf 44533509398541)) (node (lf 130304812916909) (lf 1008923977362178134) (lf 130304812916909) (lf 130304812916909)) (node (lf 8412670170696942895236) (lf 7896071241543333707806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 1062940781927301158) (lf 7852597349) (lf 7852597349))) (node (node (lf 100615582834835) (lf 3342711) (lf 936856480001851424) (lf 100615582834835)) (node (lf 105564995961004) (lf 900818886352863248) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114947084) (lf 9297978763947629002798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 8559955857719852957704) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 11074117765) (lf 135256306679992) (lf 1071933684510359564) (lf 11074117765)) (node (lf 18144022470681) (lf 878297595318222876) (lf 9002947947960004640806) (lf 18144022470681)) (node (lf 4362543157) (lf 8264961083723387158552) (lf 4362543157) (lf 4362543157)) (node (lf 47834326425623) (lf 9298113888429124780108) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 80999653353768227677749252) (lf 3162391) (lf 8560117990604973473806) (lf 80999653353768227677749252)) (node (lf 3288653833) (lf 1135006073083625524) (lf 8781713156148537688168) (lf 3288653833)) (node (lf 12953575607) (lf 7822284264148849655836) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 1071941933398343700) (lf 16980353229) (lf 16980353229))) (node (node (lf 12013723795) (lf 3293509) (lf 7305703369191469744150) (lf 12013723795)) (node (lf 61026049777679) (lf 954846689523597328) (lf 61026049777679) (lf 61026049777679)) (node (lf 4899528773) (lf 9298122870339612098590) (lf 4899528773) (lf 4899528773)) (node (lf 16443547813) (lf 936849885817864248) (lf 16443547813) (lf 16443547813))) (node (node (lf 7896026205551422750854) (lf 89620666875920) (lf 8781397866791225835556) (lf 7896026205551422750854)) (node (lf 64325255864341) (lf 963875879145439248) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747527) (lf 7084369478396991160372) (lf 7449747527) (lf 7449747527)) (node (lf 909361) (lf 6493992579054663139336) (lf 909361) (lf 909361)))) (node (node (node (lf 4765048839) (lf 139104060407996) (lf 7674674273965792755724) (lf 4765048839)) (node (lf 35736342700049) (lf 1134992876326379548) (lf 8707746005082144538672) (lf 35736342700049)) (node (lf 499763) (lf 7896161310237346398232) (lf 499763) (lf 499763)) (node (lf 6510272537) (lf 882790748243132424) (lf 6510272537) (lf 6510272537))) (node (node (lf 918828892453707908) (lf 3473695) (lf 882786895388737556) (lf 918828892453707908)) (node (lf 10920940896786848186376) (lf 954868679756505152) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 106115691389105) (lf 9298167905236374257692) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 96767425511456) (lf 1843297) (lf 1843297))) (node (node (lf 83418980840616371656237060) (lf 3539279) (lf 9076897045045469675542) (lf 83418980840616371656237060)) (node (lf 131403384971407) (lf 774706000279355408) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729796874249) (lf 8264961094718503436332) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 1107994370387132486) (lf 16040911047) (lf 16040911047))) (node (node (lf 3825410069) (lf 105564055535632) (lf 8781478931584518651940) (lf 3825410069)) (node (lf 134702859460757) (lf 5829873772398985314328) (lf 134702859460757) (lf 134702859460757)) (node (lf 794705) (lf 8265060178308352278580) (lf 794705) (lf 794705)) (node (lf 16577880275) (lf 6789194527430081380360) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1204357) (lf 139104664461493) (lf 7674737322161552801800) (lf 1204357)) (node (lf 1269899) (lf 878288798956634136) (lf 8781695104366632828964) (lf 1269899)) (node (lf 93696104730989123407757334) (lf 9297870665461944008728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309199059) (lf 8265105215404137693238) (lf 16309199059) (lf 16309199059))) (node (node (lf 110511187370119) (lf 3293443) (lf 792711602964267022) (lf 110511187370119)) (node (lf 88255274414894044026257412) (lf 1134993975838007326) (lf 9002893914660080746552) (lf 88255274414894044026257412)) (node (lf 4362575925) (lf 7084324429206577840156) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1062934733606715404) (lf 1810643) (lf 1810643))) (node (node (lf 44531361898509) (lf 3408175) (lf 9076590799171296296980) (lf 44531361898509)) (node (lf 90673421238059478307651596) (lf 1008918479804039244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681115941660810297348) (lf 8264952079822667284510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 1044925283906158628) (lf 1925351) (lf 1925351))) (node (node (lf 17044108140563) (lf 3375473) (lf 1044931877552914464) (lf 17044108140563)) (node (lf 3288702993) (lf 1135001672419213328) (lf 3288702993) (lf 3288702993)) (node (lf 7181279307) (lf 9298167914032467279916) (lf 7181279307) (lf 7181279307)) (node (lf 7315497005) (lf 6124958618387998687240) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 2483101701) (lf 16577781943) (lf 7674512144379207122956) (lf 2483101701)) (node (lf 1302559) (lf 963877532842246168) (lf 7305739406784581795878) (lf 1302559)) (node (lf 9076653869361651925158) (lf 7084360455804573614104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 9298122889031309770816) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 13624270987) (lf 3162383) (lf 9002749776382260445198) (lf 13624270987)) (node (lf 100617059360903) (lf 918829992434565166) (lf 9002947964452679057476) (lf 100617059360903)) (node (lf 16980091061) (lf 7527082315773431414812) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1071941932995690510) (lf 8389369941) (lf 8389369941))) (node (node (lf 44533509529617) (lf 3391803) (lf 1044917583901622294) (lf 44533509529617)) (node (lf 130304812884109) (lf 1135024766928781398) (lf 130304812884109) (lf 130304812884109)) (node (lf 6912925767) (lf 7822320294045380313118) (lf 6912925767) (lf 6912925767)) (node (lf 7315693637) (lf 882802294390292528) (lf 7315693637) (lf 7315693637))) (node (node (lf 118208171548823) (lf 3375485) (lf 936857579513495584) (lf 118208171548823)) (node (lf 3691421747) (lf 1008905279020367888) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 8265006131814288850990) (lf 130306155323589) (lf 130306155323589)) (node (lf 909419) (lf 6051207670890045292552) (lf 909419) (lf 909419)))) (node (node (node (lf 13221798021) (lf 16376463544) (lf 7674584201973245181964) (lf 13221798021)) (node (lf 18144022437905) (lf 864776894858919964) (lf 9003074048749571244070) (lf 18144022437905)) (node (lf 106115288719541) (lf 7822284261949826400280) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 9298122900026426048596) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 95118293049483) (lf 3326231) (lf 9002947934765865107470) (lf 95118293049483)) (node (lf 7046750217) (lf 963870386754863158) (lf 7046750217) (lf 7046750217)) (node (lf 12819292335) (lf 7527172387765978988572) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 747682760361295894) (lf 6510338135) (lf 6510338135))) (node (node (lf 1220629) (lf 3227975) (lf 9002803823975835500566) (lf 1220629)) (node (lf 91277957943850287122169870) (lf 711654505045000208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874311) (lf 7527055302971760164908) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 1107986673805738040) (lf 7047274567) (lf 7047274567))) (node (node (lf 31337759301653) (lf 89620801110032) (lf 7305703376888051138596) (lf 31337759301653)) (node (lf 93091568025198314593337364) (lf 1008916274136809488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879407054918) (lf 9297978767246163886132) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 892977) (lf 7674584199774221926408) (lf 892977) (lf 892977)))) (node (node (node (lf 13355786375) (lf 16510730462) (lf 8560226075896518934540) (lf 13355786375)) (node (lf 87045020344130017658339344) (lf 819744752982736926) (lf 8560181059691454447664) (lf 87045020344130017658339344)) (node (lf 1007679) (lf 9298122867041077215256) (lf 1007679) (lf 1007679)) (node (lf 5704851481) (lf 1062934733338279944) (lf 5704851481) (lf 5704851481))) (node (node (lf 25840603766799) (lf 3277089) (lf 6493992585651732906004) (lf 25840603766799)) (node (lf 7181033515) (lf 963877535526600768) (lf 7181033515) (lf 7181033515)) (node (lf 106115624304824) (lf 7895981169550786134046) (lf 106115624304824) (lf 106115624304824)) (node (lf 794657) (lf 107760394469408) (lf 794657) (lf 794657))) (node (node (lf 99516339626131) (lf 3211609) (lf 882795691481792544) (lf 99516339626131)) (node (lf 7010555477762724118670) (lf 864777994168942608) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 110514274869385) (lf 7822284272944942678060) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 1062977065811017832) (lf 15503777959) (lf 15503777959))) (node (node (lf 84626873552489231146975240) (lf 112161125400592) (lf 8560172045895129923620) (lf 84626873552489231146975240)) (node (lf 9002857885867424759956) (lf 6715317487938654404632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535388905489) (lf 9298113875234985246772) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 8560081958509419560968) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1204359) (lf 65428660084791) (lf 8560226073697495678984) (lf 1204359)) (node (lf 51129505521685) (lf 864780748853870616) (lf 9076861023945032040484) (lf 51129505521685)) (node (lf 135802102669491) (lf 7527046284777389129752) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 7822320312737077985344) (lf 1744981) (lf 1744981))) (node (node (lf 109960357789828) (lf 3449251) (lf 1062927584633028622) (lf 109960357789828)) (node (lf 810742502000967812) (lf 819749701120606252) (lf 9002902921859335503928) (lf 810742502000967812)) (node (lf 4094074925) (lf 8264916049926136627228) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 698140415144149006) (lf 1827019) (lf 1827019))) (node (node (lf 26940249612303) (lf 3522863) (lf 9002839851673342902292) (lf 26940249612303)) (node (lf 130304007577771) (lf 963886874261880867) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713432342661) (lf 7527091324072197799966) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1107975678689460260) (lf 1990891) (lf 1990891))) (node (node (lf 30238650327059) (lf 3195253) (lf 1107982273275625504) (lf 30238650327059)) (node (lf 3288702993) (lf 900815587817930768) (lf 3288702993) (lf 3288702993)) (node (lf 1679437) (lf 7822230230848925761582) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 8707502788712033533960) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 4630618117) (lf 16577781975) (lf 6493929530858903093260) (lf 4630618117)) (node (lf 86441664369572614550798358) (lf 1134990677303123992) (lf 9002839861568947552294) (lf 86441664369572614550798358)) (node (lf 9076653868811560468630) (lf 7896017195049270280216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 7896161336625625464904) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 24740957888523) (lf 3440913) (lf 7674593210272011567118) (lf 24740957888523)) (node (lf 1035923583015338118) (lf 1135002774548742190) (lf 8707908146763358076998) (lf 1035923583015338118)) (node (lf 9298023808193998979228) (lf 9297969746852769595420) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369885) (lf 738675560972320788) (lf 8389369885) (lf 8389369885))) (node (node (lf 82209907429036952849072136) (lf 3375425) (lf 7305649325995941199894) (lf 82209907429036952849072136)) (node (lf 8707709976289488486540) (lf 711652306021711888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127008023044231) (lf 7822338308443889827870) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 1044931880975925296) (lf 15906709733) (lf 15906709733))) (node (node (lf 118208171532435) (lf 3473789) (lf 1062963868517138464) (lf 118208171532435)) (node (lf 12282388627) (lf 918834384642424848) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 7822338317239982850094) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 738665108095631368) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1543577607) (lf 2072701) (lf 8707610877302113878028) (lf 1543577607)) (node (lf 53328528793617) (lf 954852741669879836) (lf 7674674293757002055728) (lf 53328528793617)) (node (lf 12953526455) (lf 7822320290746845429784) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 698136016694919176) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 112710479093893) (lf 3391773) (lf 6493929535256949604372) (lf 112710479093893)) (node (lf 3825508361) (lf 1135007172595253302) (lf 3825508361) (lf 3825508361)) (node (lf 1564847) (lf 7896125283639350624284) (lf 1564847) (lf 1564847)) (node (lf 6376054815) (lf 891797948437413910) (lf 6376054815) (lf 6376054815))) (node (node (lf 29139004497941) (lf 3375437) (lf 8707691947592964833302) (lf 29139004497941)) (node (lf 131403519221931) (lf 819740897712504848) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259986953) (lf 7084360466799689891884) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 1062957274601717828) (lf 7986798663) (lf 7986798663))) (node (node (lf 31337759301641) (lf 94562496643088) (lf 8781442902787499622436) (lf 31337759301641)) (node (lf 99517816152213) (lf 1008918473160097808) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407022094) (lf 7896071253637961613364) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 663601) (lf 6494001586253917896712) (lf 663601) (lf 663601)))) (node (node (node (lf 11208417415) (lf 135255903944894) (lf 5534689832924518449166) (lf 11208417415)) (node (lf 319523) (lf 900809546275553310) (lf 8560226095687728234544) (lf 319523)) (node (lf 1564861) (lf 6641539521041959993372) (lf 1564861) (lf 1564861)) (node (lf 1549291054145634328) (lf 698136016963354636) (lf 1549291054145634328) (lf 1549291054145634328))) (node (node (lf 81604190059559036492267526) (lf 3260711) (lf 8560027921910960783380) (lf 81604190059559036492267526)) (node (lf 15772000427) (lf 1135012667535679552) (lf 15772000427) (lf 15772000427)) (node (lf 565315) (lf 7084333437505344225310) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 129752774836256) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 99516071190661) (lf 3342681) (lf 1062939679260966944) (lf 99516071190661)) (node (lf 1450033) (lf 963857187447488528) (lf 1450033) (lf 1450033)) (node (lf 128107132035269) (lf 7527172396562072010796) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 1071986464089030764) (lf 15638241481) (lf 15638241481))) (node (node (lf 101715094446217) (lf 117653515821072) (lf 7674737337554715590692) (lf 101715094446217)) (node (lf 1499191) (lf 7822122132363240767512) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 7379562420672666271798) (lf 6510223433) (lf 6510223433)) (node (lf 13724936101522781667380) (lf 7231952413996934955016) (lf 13724936101522781667380) (lf 13724936101522781667380))))) (node (node (node (node (lf 1335435) (lf 1684411688424226870) (lf 9076861008551869251592) (lf 1335435)) (node (lf 85837127663781805736280076) (lf 918823944382414872) (lf 7305703377987562766374) (lf 85837127663781805736280076)) (node (lf 101717107859607) (lf 6641611576436974796824) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704818709) (lf 7822338327135587500096) (lf 5704818709) (lf 5704818709))) (node (node (lf 1138699) (lf 3178761) (lf 6125057700878335901710) (lf 1138699)) (node (lf 8412526040113556504708) (lf 918828892922937388) (lf 8707908139066776682552) (lf 8412526040113556504708)) (node (lf 8389107757) (lf 7084333436405832597532) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 792718756098211854) (lf 1663131) (lf 1663131))) (node (node (lf 26939175837705) (lf 3473717) (lf 8781541973183208931348) (lf 26939175837705)) (node (lf 103915728511141) (lf 1008922877850550356) (lf 103915728511141) (lf 103915728511141)) (node (lf 117111747289221) (lf 9297978755151535980574) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 882796796832153638) (lf 1990819) (lf 1990819))) (node (node (lf 84023517438318590189256710) (lf 3211639) (lf 1044936275599491104) (lf 84023517438318590189256710)) (node (lf 4362477585) (lf 1008901980485435408) (lf 4362477585) (lf 4362477585)) (node (lf 59928551661581) (lf 7527091332868290822190) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 6051198663690790535176) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 10000343173) (lf 16577896633) (lf 828739301008474124) (lf 10000343173)) (node (lf 999886538786652302) (lf 878288799225069596) (lf 8560181054193896308774) (lf 999886538786652302)) (node (lf 31339772813337) (lf 7379517368183718068248) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376054807) (lf 9298122893429356281928) (lf 6376054807) (lf 6376054807))) (node (node (lf 42333143965709) (lf 3358995) (lf 8560081961807954444302) (lf 42333143965709)) (node (lf 3825524773) (lf 918833290969448500) (lf 9003083073541012045894) (lf 3825524773)) (node (lf 4362592287) (lf 8264961085922410414108) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 891797948303196180) (lf 15101304989) (lf 15101304989))) (node (node (lf 5570224147) (lf 3178821) (lf 8781388851895389683734) (lf 5570224147)) (node (lf 26941189316623) (lf 819738698689216528) (lf 26941189316623) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 7896161313535881281566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 1107982275759226928) (lf 16443613413) (lf 16443613413))) (node (node (lf 7895918115861830975622) (lf 83565232717840) (lf 7305658340891777351716) (lf 7895918115861830975622)) (node (lf 64324987412517) (lf 1135007169977434128) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 8265096203806836424750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909417) (lf 936823494652723208) (lf 909417) (lf 909417)))) (node (node (node (lf 2617368583) (lf 139104664527069) (lf 7674638245168773726220) (lf 2617368583)) (node (lf 53328528777241) (lf 963877533110681628) (lf 9076626843361478115376) (lf 53328528777241)) (node (lf 12416622745) (lf 7822338305145354944536) (lf 12416622745) (lf 12416622745)) (node (lf 6510272597) (lf 738675560167014408) (lf 6510272597) (lf 6510272597))) (node (node (lf 918820095354028164) (lf 3522845) (lf 9002686729286012026900) (lf 918820095354028164)) (node (lf 7046897713) (lf 918839888039215168) (lf 7046897713) (lf 7046897713)) (node (lf 4362543153) (lf 8265096193911231774748) (lf 4362543153) (lf 4362543153)) (node (lf 15101321375) (lf 1098963531296833558) (lf 15101321375) (lf 15101321375))) (node (node (lf 46732801187861) (lf 3539277) (lf 7305793441184017317910) (lf 46732801187861)) (node (lf 105015240155279) (lf 954848888546885648) (lf 105015240155279) (lf 105015240155279)) (node (lf 4899512329) (lf 8264952087519248678956) (lf 4899512329) (lf 4899512329)) (node (lf 16577798375) (lf 1044943975603830854) (lf 16577798375) (lf 16577798375))) (node (node (lf 31338296188949) (lf 98966985670672) (lf 7305739405685070168100) (lf 31338296188949)) (node (lf 101716973625493) (lf 1135023662652096528) (lf 101716973625493) (lf 101716973625493)) (node (lf 663629) (lf 8265042163909842763828) (lf 663629) (lf 663629)) (node (lf 7852679251) (lf 7674593206973476683784) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1122313) (lf 794689) (lf 6124994650483552600078) (lf 1122313)) (node (lf 1400995) (lf 954852741804097566) (lf 8781695110963702595632) (lf 1400995)) (node (lf 1564851) (lf 7526983236581629083676) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 747682759690207244) (lf 778333) (lf 778333))) (node (node (lf 86871016292486) (lf 3457321) (lf 6494001592850987663380) (lf 86871016292486)) (node (lf 1417261) (lf 963880282359513160) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 7895990176750040891422) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 747687708499165220) (lf 942181) (lf 942181))) (node (node (lf 117110136348821) (lf 3490139) (lf 936839987327189024) (lf 117110136348821)) (node (lf 3288719405) (lf 810742494416699408) (lf 3288719405) (lf 3288719405)) (node (lf 1044949476249747652) (lf 7896125292435443646508) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 1108016360619688046) (lf 16040960235) (lf 16040960235))) (node (node (lf 101165338640520) (lf 123151745310736) (lf 9002902910864219226148) (lf 101165338640520)) (node (lf 65424767508503) (lf 6420178589958019465240) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 9298023804341949300790) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662549) (lf 8707691939896383438856) (lf 16443662549) (lf 16443662549)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16443547861) (lf 8560172030501967134728) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 734172511369134104) (lf 9002947946860493013028) (lf 1286299)) (node (lf 93696104730989123407855654) (lf 7822131139562495524888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 9298077847537477845046) (lf 1728595) (lf 1728595))) (node (node (lf 4899086345) (lf 3227907) (lf 9002686725987477143566) (lf 4899086345)) (node (lf 3557072901) (lf 1008895937332641822) (lf 7305793459875714990136) (lf 3557072901)) (node (lf 1400987) (lf 6420241642551826022428) (lf 1400987) (lf 1400987)) (node (lf 1007699) (lf 936833944040112140) (lf 1007699) (lf 1007699))) (node (node (lf 9346855575561) (lf 3457325) (lf 7305703368091958116372) (lf 9346855575561)) (node (lf 90671650296583557193433100) (lf 954875276826345539) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 46734412161093) (lf 7527082316872943042590) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 936838887815544859) (lf 1990885) (lf 1990885))) (node (node (lf 7822230220957683957892) (lf 3195235) (lf 882802288551657504) (lf 7822230220957683957892)) (node (lf 4362477615) (lf 954857684640038928) (lf 4362477615) (lf 4362477615)) (node (lf 1044949476249731208) (lf 9298113870836938735660) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 8707493781512778776584) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1089541) (lf 2023639) (lf 666609712812425228) (lf 1089541)) (node (lf 990895282651873428) (lf 954870333587488792) (lf 9002803832771928522790) (lf 990895282651873428)) (node (lf 105015642742935) (lf 8264925054926368129048) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 8265096213702441074752) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 11476770955) (lf 3195149) (lf 7674584203072756809742) (lf 11476770955)) (node (lf 3691307015) (lf 1135001675037114412) (lf 9002902928456405270596) (lf 3691307015)) (node (lf 16980123837) (lf 9297942725255005323292) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 936826796073680910) (lf 8389402717) (lf 8389402717))) (node (node (lf 26940249612297) (lf 3424567) (lf 828744798566613014) (lf 26940249612297)) (node (lf 130304007577741) (lf 1135024762163740707) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412670172895966150788) (lf 8265006123018195828766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 1071947981182058534) (lf 7047258181) (lf 7047258181))) (node (node (lf 118207768879251) (lf 3449251) (lf 1044942872669356064) (lf 118207768879251)) (node (lf 12886352046) (lf 918833285130780688) (lf 12886352046) (lf 12886352046)) (node (lf 100344827939109294114897932) (lf 7527136368864564609070) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 8707529810309797806088) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 13221601413) (lf 16510779576) (lf 6493992581253686394892) (lf 13221601413)) (node (lf 18144022470673) (lf 810737553593761820) (lf 8707908129171172032550) (lf 18144022470673)) (node (lf 35737953542169) (lf 9297978751853001097240) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426780905495) (lf 8265105227498765598796) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 81000833945388945089052676) (lf 3211543) (lf 8707691943194918322190) (lf 81000833945388945089052676)) (node (lf 7046832167) (lf 1135014320561684532) (lf 9076861061328427384936) (lf 7046832167)) (node (lf 12953575599) (lf 7896071240443822080028) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 85222217744406) (lf 14832738461) (lf 14832738461))) (node (node (lf 14161207443) (lf 3342661) (lf 7674638250666331865110) (lf 14161207443)) (node (lf 91276186993368266130636814) (lf 963853888912556048) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259987013) (lf 9298167906335885885470) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1044936279022436408) (lf 15369543845) (lf 15369543845))) (node (node (lf 1253401) (lf 85766403489808) (lf 9002758795676143108132) (lf 1253401)) (node (lf 64324987297813) (lf 1008911876090232848) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436399631) (lf 7379517383576880857140) (lf 5436399631) (lf 5436399631)) (node (lf 7449747505) (lf 6789140484234552836104) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 9597689991) (lf 1139544861982818492) (lf 8707691942095406694412) (lf 9597689991)) (node (lf 53328528744465) (lf 1135014318951071772) (lf 9002893910262034235440) (lf 53328528744465)) (node (lf 499755) (lf 8265096191712208519192) (lf 499755) (lf 499755)) (node (lf 5839069209) (lf 891797947497889800) (lf 5839069209) (lf 5839069209))) (node (node (lf 1171471) (lf 3490079) (lf 1062930883167911956) (lf 1171471)) (node (lf 1400875) (lf 954870336271843392) (lf 1400875) (lf 1400875)) (node (lf 106115557171377) (lf 7379472335485979164702) (lf 106115557171377) (lf 106115557171377)) (node (lf 794717) (lf 96765278027808) (lf 794717) (lf 794717))) (node (node (lf 86321931657363) (lf 3375445) (lf 747687700647411744) (lf 86321931657363)) (node (lf 105015105872015) (lf 783713199668314128) (lf 105015105872015) (lf 105015105872015)) (node (lf 7047028745) (lf 9297978762848117375020) (lf 7047028745) (lf 7047028745)) (node (lf 16040911015) (lf 1044949473161969744) (lf 16040911015) (lf 16040911015))) (node (node (lf 2214797321) (lf 105557613084688) (lf 9002839860469435924516) (lf 2214797321)) (node (lf 134702322458773) (lf 6346382606463792283672) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223377) (lf 9298077846437966217268) (lf 6510223377) (lf 6510223377)) (node (lf 16577880243) (lf 7231916385199915925512) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1335429) (lf 139104664330421) (lf 8560181037701221892104) (lf 1335429)) (node (lf 1286173) (lf 774708756306296856) (lf 9003056033251550101540) (lf 1286173)) (node (lf 93696104730988573316399126) (lf 6641602569237720039448) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916691) (lf 9298122883533751631926) (lf 14295916691) (lf 14295916691))) (node (node (lf 110511187370117) (lf 3318163) (lf 828740400520101902) (lf 110511187370117)) (node (lf 99517413499013) (lf 1135014319085289502) (lf 7674737348549831868472) (lf 99517413499013)) (node (lf 4362575917) (lf 7527046286976412385308) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1071941932861472780) (lf 1810635) (lf 1810635))) (node (node (lf 18143082831881) (lf 3440943) (lf 7231952420594004721684) (lf 18143082831881)) (node (lf 90673421238059478307602444) (lf 1135019267223158860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926681115943859833552900) (lf 9297969747952281223198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 1062939682415673380) (lf 1990887) (lf 1990887))) (node (node (lf 30238650343447) (lf 3408241) (lf 1062946276330831904) (lf 30238650343447)) (node (lf 401453) (lf 810743593928343568) (lf 401453) (lf 401453)) (node (lf 15772262603) (lf 6715425586424339398702) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 6493893499862860808200) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 4630585349) (lf 16577650871) (lf 8707529812508821061644) (lf 4630585349)) (node (lf 18144022421519) (lf 1008895936929988632) (lf 7674674288259443916838) (lf 18144022421519)) (node (lf 9076653869361651925142) (lf 7379508360984463310872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 9298167925027583557696) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 7453250302387237781643) (lf 3244303) (lf 9076536752677232869390) (lf 7453250302387237781643)) (node (lf 127005875364007) (lf 918841538044854318) (lf 9076861041537218084932) (lf 127005875364007)) (node (lf 12684992669) (lf 7822230220953321111580) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1107970730014720014) (lf 6241820701) (lf 6241820701))) (node (node (lf 82208726765350394861289480) (lf 3473723) (lf 1062931982679539734) (lf 82208726765350394861289480)) (node (lf 6936768500368374268044) (lf 1135030262339436640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217821732469624815622) (lf 7896107270340352737310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 891809493645049904) (lf 7852564549) (lf 7852564549))) (node (node (lf 100615582834823) (lf 3391869) (lf 1044943972181000224) (lf 100615582834823)) (node (lf 12282405043) (lf 1135006070465789968) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 9298023799943902789678) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 6493929528659879837704) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 7231862348606289805445) (lf 1024123) (lf 8707601870102859120652) (lf 7231862348606289805445)) (node (lf 35736342749209) (lf 878307490923020316) (lf 9076861025044543668262) (lf 35736342749209)) (node (lf 101717107974297) (lf 7896071238244798824472) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 9298167936022699835476) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 112710479093899) (lf 3408153) (lf 9076734911060837531662) (lf 112710479093899)) (node (lf 3825606693) (lf 963877534855512118) (lf 3825606693) (lf 3825606693)) (node (lf 12819292319) (lf 8265042150715703230492) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 792718756635082774) (lf 794719) (lf 794719))) (node (node (lf 15944596496403) (lf 3260743) (lf 9076590800270807924758) (lf 15944596496403)) (node (lf 91277957943850287122137102) (lf 774704900767711248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120453641) (lf 8264925065921484406828) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 891820488761327684) (lf 7047274535) (lf 7047274535))) (node (node (lf 1677910037) (lf 86865915133968) (lf 7674638258362913259556) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 1135017065582231568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12322848423588385046542) (lf 7379562419573154644020) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 860241) (lf 8560027915313891016712) (lf 860241) (lf 860241)))) (node (node (node (lf 10134610055) (lf 16510730430) (lf 9002947933666353479692) (lf 10134610055)) (node (lf 87046201075363972919787536) (lf 864780749256523806) (lf 8707755012281399296048) (lf 87046201075363972919787536)) (node (lf 417835) (lf 9298167903037351002136) (lf 417835) (lf 417835)) (node (lf 6510157849) (lf 1071941932593037320) (lf 6510157849) (lf 6510157849))) (node (node (lf 2080514063) (lf 3260709) (lf 6789140490831622602772) (lf 2080514063)) (node (lf 90068884478223274941366282) (lf 1008911880586788928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115624304816) (lf 8264916051025648255006) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709958095056) (lf 108862053597216) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 86321931657349) (lf 3227993) (lf 891802890870751264) (lf 86321931657349)) (node (lf 8781505959783715651750) (lf 900806791724777488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035271) (lf 7896071249239915102252) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1071984265065775208) (lf 1908841) (lf 1908841))) (node (node (lf 84122774184073) (lf 112155286855696) (lf 8707745998485074772004) (lf 84122774184073)) (node (lf 9002839869819446395028) (lf 7084252369413516525592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 8265105214304626065460) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 8707655911099364409352) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 1335431) (lf 1684411689229664342) (lf 8707908112678497615880) (lf 1335431)) (node (lf 85835946946058649289785356) (lf 878307490654584856) (lf 9076870031144286797860) (lf 85835946946058649289785356)) (node (lf 105015777091751) (lf 7895981166252251250712) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933445) (lf 7896107289032050409536) (lf 5704933445) (lf 5704933445))) (node (node (lf 900803497552822404) (lf 3482023) (lf 1071934784021987342) (lf 900803497552822404)) (node (lf 1026919682631049378) (lf 864785697394393132) (lf 9076689898154307928120) (lf 1026919682631049378)) (node (lf 4094074909) (lf 9297933718055750565916) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 85221680873486) (lf 1826971) (lf 1826971))) (node (node (lf 44532435656719) (lf 3375413) (lf 7305793440084505690132) (lf 44532435656719)) (node (lf 95119232770189) (lf 963886879429279828) (lf 95119232770189) (lf 95119232770189)) (node (lf 125908377215173) (lf 7822239229252087496734) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 792724797103849499) (lf 1925315) (lf 1925315))) (node (node (lf 30238650327047) (lf 3277173) (lf 882806686598234144) (lf 30238650327047)) (node (lf 4362477585) (lf 918829986595848208) (lf 4362477585) (lf 4362477585)) (node (lf 59928820162629) (lf 8264952088618760306734) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 8781289765007005958152) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 4630683653) (lf 16577781943) (lf 738667307118886924) (lf 4630683653)) (node (lf 86441664369572614550798350) (lf 1135014318682636312) (lf 7305793449980110340134) (lf 86441664369572614550798350)) (node (lf 1515577) (lf 8264952076524132401176) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 8265096218100487585864) (lf 1761367) (lf 1761367))) (node (node (lf 42333143932939) (lf 3457297) (lf 8560036925811680657422) (lf 42333143932939)) (node (lf 1035927981061849222) (lf 819754099167117364) (lf 9003056051943247773766) (lf 1035927981061849222)) (node (lf 1564735) (lf 7084369465202851627036) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 747682760227078164) (lf 15101305045) (lf 15101305045))) (node (node (lf 82209907429036952849055752) (lf 3408193) (lf 7674584207470803320854) (lf 82209907429036952849055752)) (node (lf 8707709974640019669132) (lf 774702701744422928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1035945575462789314) (lf 7896125284738862252062) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 1062946279485440048) (lf 16443580645) (lf 16443580645))) (node (node (lf 100615985488007) (lf 3506557) (lf 1108015258624950304) (lf 100615985488007)) (node (lf 16308953267) (lf 954863182198259728) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 7896125293534955274286) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 747672307484590088) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 2617319431) (lf 8389566573) (lf 6789194529629104635916) (lf 2617319431)) (node (lf 53330676293663) (lf 954848888547205148) (lf 8560118009296671146032) (lf 53330676293663)) (node (lf 12416639129) (lf 7896107267041817853976) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 698139315229851656) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 112711552835717) (lf 3440925) (lf 6789077440436839301140) (lf 112711552835717)) (node (lf 7046897701) (lf 1135014320695902262) (lf 7046897701) (lf 7046897701)) (node (lf 1564831) (lf 8265060165114212745244) (lf 1564831) (lf 1564831)) (node (lf 778271) (lf 1044920335768289302) (lf 778271) (lf 778271))) (node (node (lf 46731190542357) (lf 3391821) (lf 8781478923887937257494) (lf 46731190542357)) (node (lf 105015240155303) (lf 864776894657298448) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436416069) (lf 7527082324569524437036) (lf 5436416069) (lf 5436416069)) (node (lf 7986798631) (lf 1071964473856475204) (lf 7986798631) (lf 7986798631))) (node (node (lf 1677910025) (lf 107213926793232) (lf 9002803831672416895012) (lf 1677910025)) (node (lf 134702322573461) (lf 1135019264605519888) (lf 134702322573461) (lf 134702322573461)) (node (lf 12322920488879004368910) (lf 8265006135112823734324) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 13577299093589848621104) (lf 6789149491433807593480) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 13355901063) (lf 1024097) (lf 6051198666989325418510) (lf 13355901063)) (node (lf 352291) (lf 900827138461597726) (lf 8707800048277673082928) (lf 352291)) (node (lf 1548467) (lf 6715326497336932417564) (lf 1548467) (lf 1548467)) (node (lf 1549285556453179416) (lf 698139315498287116) (lf 1549285556453179416) (lf 1549285556453179416))) (node (node (lf 96217938911371) (lf 3309863) (lf 8707601874500905631764) (lf 96217938911371)) (node (lf 11745452171) (lf 1135014321366990912) (lf 11745452171) (lf 11745452171)) (node (lf 581699) (lf 7379481342685233922078) (lf 581699) (lf 581699)) (node (lf 15101313232) (lf 130852286480416) (lf 15101313232) (lf 15101313232))) (node (node (lf 117108257235077) (lf 3359067) (lf 1071946878649925664) (lf 117108257235077)) (node (lf 3288719405) (lf 1008893184392282128) (lf 3288719405) (lf 3288719405)) (node (lf 114912455598217) (lf 8265042159511796252716) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 1099008061853302892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 84122707067016) (lf 117658683621392) (lf 8560181053094384680996) (lf 84122707067016)) (node (lf 31339772796967) (lf 7895909108658213191704) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 7527136373262611120182) (lf 5436416017) (lf 5436416017)) (node (lf 13724904574675183108148) (lf 7305739390291907379208) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1597579) (lf 13798700558169410289718) (lf 9003083039456151584776) (lf 1597579)) (node (lf 85837127663780156267462668) (lf 918817891968114712) (lf 7674638259462424887334) (lf 85837127663780156267462668)) (node (lf 135802102669479) (lf 6715398552731947221016) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433429) (lf 7896125303430559924288) (lf 7852433429) (lf 7852433429))) (node (node (lf 1006739467) (lf 3211529) (lf 6493992582353198022670) (lf 1006739467)) (node (lf 1368103) (lf 918841537910636588) (lf 8781713129760258621496) (lf 1368103)) (node (lf 8389107741) (lf 7527055294175667142684) (lf 8389107741) (lf 8389107741)) (node (lf 999920077649821850) (lf 828747553117241358) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 44531361882121) (lf 3506485) (lf 9003074038853966594068) (lf 44531361882121)) (node (lf 97318390243469) (lf 1135023665269669972) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670172896167502018) (lf 7379562407478526738462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 891803996086911014) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 1062950674377408544) (lf 84023517546404981246148614)) (node (lf 106114751783085) (lf 1135002771930857488) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 7822239238048180518958) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598604) (lf 6124985639985762959368) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 11074084997) (lf 16577798329) (lf 936825693675978764) (lf 11074084997)) (node (lf 999903581552459926) (lf 774708756574732316) (lf 8707755006783841157158) (lf 999903581552459926)) (node (lf 4362543159) (lf 7527091320773662916632) (lf 4362543159) (lf 4362543159)) (node (lf 7986667591) (lf 9298167929425630068808) (lf 7986667591) (lf 7986667591))) (node (node (lf 42334217707533) (lf 3195157) (lf 8707655914397899292686) (lf 42334217707533)) (node (lf 2617548809) (lf 954862087988478004) (lf 9076897071433748742214) (lf 2617548809)) (node (lf 4228309039) (lf 9297978754052024352796) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 936833944576983060) (lf 14832804045) (lf 14832804045))) (node (node (lf 82814444134824463330082835) (lf 3195205) (lf 6494001593950499291158) (lf 82814444134824463330082835)) (node (lf 61026184060967) (lf 864774695634010128) (lf 61026184060967) (lf 61026184060967)) (node (lf 1035945575395639430) (lf 8265096195010743402526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 882806692436803640) (lf 15906676933) (lf 15906676933))) (node (node (lf 7896026205551489900690) (lf 89620398407696) (lf 7674593222366639472676) (lf 7896026205551489900690)) (node (lf 64324987412501) (lf 900825483422728208) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132620) (lf 9298113871936450363438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 1044909887320227848) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 4764852231) (lf 139104597410012) (lf 8560081960708442816524) (lf 4764852231)) (node (lf 35736342732817) (lf 1008895937198424092) (lf 7305793455477668479024) (lf 35736342732817)) (node (lf 12953526425) (lf 7896125281440327368728) (lf 12953526425) (lf 12953526425)) (node (lf 5839167561) (lf 747682759421771784) (lf 5839167561) (lf 5839167561))) (node (node (lf 918828891447050372) (lf 3359007) (lf 738671705165398036) (lf 918828891447050372)) (node (lf 7046832137) (lf 918839882200670272) (lf 7046832137) (lf 7046832137)) (node (lf 4362543137) (lf 9298113862040845713436) (lf 4362543137) (lf 4362543137)) (node (lf 1827031) (lf 90170355646496) (lf 1827031) (lf 1827031))) (node (node (lf 83418980732527781374738436) (lf 3359055) (lf 9076680872263355498518) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 963856087935844368) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259970569) (lf 9297969755648862617644) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1062958374113345606) (lf 15638257863) (lf 15638257863))) (node (node (lf 2214797333) (lf 100059182293008) (lf 7674674287159932289060) (lf 2214797333)) (node (lf 134702591025317) (lf 1008923970718318608) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 9298059832039456702516) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 8560036922513145774088) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1140924423) (lf 3162371) (lf 6493929531958414721038) (lf 1140924423)) (node (lf 1466531) (lf 954849988058832926) (lf 9003056039848619868208) (lf 1466531)) (node (lf 1564843) (lf 7822131141761518780444) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 792718755963994124) (lf 761931) (lf 761931))) (node (node (lf 95667109314694) (lf 3244331) (lf 6789149498030877360148) (lf 95667109314694)) (node (lf 26941055082509) (lf 963880284506996808) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630403) (lf 8264925058224903012382) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 792723704772952100) (lf 942183) (lf 942183))) (node (node (lf 6641530511650192507012) (lf 3539291) (lf 1044926379994693664) (lf 6641530511650192507012)) (node (lf 4362477615) (lf 819749693805658128) (lf 4362477615) (lf 4362477615)) (node (lf 936859236700815496) (lf 8265060173910305767468) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726059) (lf 1108019659154571380) (lf 15906726059) (lf 15906726059))) (node (node (lf 101165338624136) (lf 123158389325840) (lf 9076689887159191650340) (lf 101165338624136)) (node (lf 30239992635415) (lf 6641539518842936737816) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027423944) (lf 7896107283534492270646) (lf 14027423944) (lf 14027423944)) (node (lf 16443662517) (lf 8781478916191355863048) (lf 16443662517) (lf 16443662517)))))))
set_option maxRecDepth 524288 in
private def p40477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeca06544780b608bc0ce5445933e22baa21c00d001206ea29bc4ff0a6d51064c588caa87f01cc29d43f3904e20a40df43ef87e611dc1f7543d8d6e50ee36c86f092c701e44b15439835a1b8432a49878e02205c4c389ab133950de345943589a221c2871c03b0122004c06f41c383d6078c87141bf838600540df543390524e0aa18c279008a0a52a17c4490876111461d542da85a438c0ec90d2a85b07940e79126a85705040bf54298d6e1bc23d4c01b019e4bd23d2c7a90e0a1e92a13c9b5120f264c483542585d20d32a11c6250d3d508605280da8573133c26982b8a83f507c50a82531415507e126826514dd5076266842aa83705040de54178bd2505aa0cc95713622582a0bc0f10f62432aa0ac4c909d9504e05f8cd6a82305040c2540f814a03eaa06c0a501bd502e98b84890fce0ee2a04cc19049a33ba986c209261a1a7aa03c76b0571501607f82f3014a0cdaa01c4fd0d6e1ae429353a590ee314a37cd3a528051bde37c868b0ded249e4d38926a807500c5fc82471815500e1268259190550069ff940104d609546005401a7fe302c1298c50a7ff093413382651a4d08a61038228a7434e84135826704c22fba9fec6dd0de14fee9fd826504a6097c5f253fba7f62fbc1238c00a7f7093412c8c78a7f3029406e53f7841a081c06e53f5814a03f29f9c3d302fd4fc613e82f300494fbe59a8b3304962d229f6c33d17254fae26384e8a7d3005c38f49979316265a9f3c3af09114f9613d87670e3d4f0603393c0a7c726ac44f53e1929226a444e53df802a4f7600d80fca7b70bc41b653d9808214929ebc04b0a494f5627a850aa7a726a44a453d1a7a24f4c8bf82bb22e54f4e16982c722cd4f468b4918d058245e29e7c6910d3a16ea9e6c11b0252049c82e53cb966a092459f53c9968e2cf40cc8b34a78f3bcc76081db039239ac0348ed6a78b13d439385590a154f0e0ef861d18cd1f863f0869ea7830bc405580fa901f203c43153bf828206029dec4d7047d4eee2c586a50b41039637184d710e50386070800b01c94bbe26792eea7731b7c41c8870a76f080c260818f04694ed610184c301e608da9d9c4cb27632084438423f841208fa9d7c4cb0db621c43b184a70d7621943be939c8b4f1b6c9d545a38b4619fc2d353ad8d82200c43353ab899621ca9d4c26704c24e9e43b8bfaa74b099c130825517c94e8e637887918a14e869d08bf904be31429d0c25904ca33229cfc6c510c94e7643188650fbe062639e871e8307060c0068188a73700140018599018d13ce13c803f0e8a0f7c14d44f189e611d4278409b8136002404c488580d20262441c007110a220a9ccc7810b2516ae05485ab01bd4e5603b9394a72f208443886930fd54c6e1cf931a91a3269c468539589fe193c9c9c7690a7d4e4626a88748a3f1ce428f538f8e761dda9c6c27b05694e1e13d9386a7170d649c4c27b0eda0ad29c3c41d056d4e1622b884aa707134443753818ec20ada9bfc27b0ec20ad29bec3b7091125c627f856f0ebe14f2445c88b12e219da9bdc14103814de613d82b0a6ef09ec4b153758cf21b94300537389fa09e40268024a6e3182c34f536f8c2a19da4ccc56b118516d639f85b50a4d22fe4d588be911f223c4cc4ead9d5a1a7a9b6c6370ced4dae2b788c38ebe4d92449c97502be224c46140af841a02ba1a8c35706a212229b4c98b12e14d9e05680fc8a7313fc29c536589fe14ea9b1c7650eda0dba9b0c27b26c14d5627f9354a6c30adc3b0876d0b054d7e2e7935d912e23929adc7410f454d664af89aca6af0ae43b3876b10e94d563b6853aa6a71dac15b535184f60ae29a7c14103754d362fd86f0a5af1af496b534b895e089a9a4c16b02ee0092113c6c3044d4d1e35f862ca68b1da49a1c4ff0a7d4d0627f876d0a7d4cce1039332a67f09ec3b682b8a67b1294277533b928222a64cf88a8a673129c2775331840e4cc24afc9bb12bd4cde4a189219316230244dc89b12414cd64d5893e92c71db415b4897912e258a481c9b112054c9e1039326a6671b1c998c4a504514cbe33b932d927e26ac4b652d98d8e4b62995c91b134e235a993c6c9264d4ca6104820d01f94c9e2598228a64b1df43d053239236269c4d94895912a249c204532185e20dba98fd2d5136d4c760418fb89323225c4c8531b894613a298cc0d504514c5e13e827f091122ee33f88bb0ba6226c4b2531585e20cd2989c4b10f3a219a988c067012a002c07e52f189724bc2987c897116e04ca46ac937117326c446a4899913222e2120c0f904814c360a3823ea6170f3449b891993622462984c5010a061a7a983c49d0d6a4b4a982c3d125f94c0e03b853aa6031e2c18652ff875e4bf617884a909114b7e10086b5043519f633e92dea5f712ac97cc17125994bde25483a706694bd6114822509560612979c34d08de1022978c3ad08114bbe10481ab047d4bb63a18524930b03b484641018202004c081491591362452440c881130a1c02488c9931221242e4dd890aa5d7050401252e984120902973c60b0c5d26be4d889aea5cb019c07e52e3926a237e4dd88de91cf260c47352e188ee10b296fc67f0ba54b7625084e8a5b712a419852d9840e036496bc4af04514b5644c88daa5a7080405d821d25a304cc967c8d5136222ca113c20702e6089a966c207044d) (q (ReplayFast.packedGroup 6 0xf490491eb21e618fc30e81e518aa315c305862d0d161942213d1df038e07bc8799171084e46fca65920910761bdc90383ef0dda0f145d654cb80ca530631f947328e151ee8b890f323be20ec37b920707de1bb41e28ddc884f45c48ef827b0ec20adc15a8429084e06cc904863f28f653048e75473929226a44b59472a99352fca63d0f3298b00f404854c389b60e3c627931b182d52de8fa91370c82477c0ec806309ee52dc8df8759133b267429754b7a96e47d489b864123be1dcc784827b056e0ad4a5984cd22e253048e79481214e08ec1178b74a983136c1c78bc526362e22a5fc13b0c3a067c33b88cd297b24cc4ba54b7a26e477c0ec913723ea52dc8df94bba3be0fe43ac806309ee1904297894f1316232c0cf813b21e600f404a54b9a1e6477c90383ef078a30baa5bc76104f60adc8fa94b3226e19043b0827b056e0ad426691df22e252d4a4091cf09b613c470b54b5a2e244dc78490a7047608bc69754b3905e195aa58d0f3295f077c8b8494d83a645c2457c8af1299517e31b863f28be0702a34d46928b152b601a813b0c3a08440af549f80be13dc320822f0a5e51444a68005115f267c45780f48a4b13f4292549783d245c2a2ec6c30449266e38287b6930f00dc30e813b0a1a067c40bc93d014f26a44624081a402029c40b875f01021c844c38841240e1cbca5191ea902f51748fa8059292a261a1edc2c9237d0d9e1ed83d3091102060418081130e2104903807f292a47d441f92090ebe0d9c8e7899b237e1d5c27f9171293e1f6ca39881712e5266e3af827b270e51bc15b9137240a0fd4321875113350d9e1628111237e429c13d82b506ce0dac4375495907e48249ebd4710c7e26764a489a912d651d24c3d1df05920b6c8df8987239d266e3ed881b133a266c4d589a9127e25ac9eb94592929524e85381072099106e49f861d135625b433d4415882a106c189540f867608b4a0754918276067aa08c94528221bfaa40c35926fd480e38887130049261e9bf83590e57429c37dc10f22e1029e90080a70df61bf4390948124121cac901949723be21044c39207237e1cbc02b91eb29261d7ca48549380ae1ddc2b59491a92247d2395c72b240e21048ef82c9292646faa40c83b2902481c3959202a957079ca39431586a60c5405582faa95306cc0fe54a78efa5296410871ea9430fd415b450b80b251c2053d201014e1cd4a40949723be21049038987237e015c28591eb294247d43af94a38ad61dda285c02f0a165162a50c0a72902525c8ef8987237e48243ab80571082481c3ed9491a8e218fc9f1c951102f26044d18816930f2104903920904f61d8415b938707ea44dca4891f509fe4f8c0eb8055130d52460eb87552921525ea4092090e6a0b2416d91bf239e09ec3b082b7056a0fd41ac8777214e014c0f5949723ea13fc2b591eb005e022c4518933134a1bfca4fc6370a7d520639a875d107e477c16481eb292e46fc8fa827b056e10a4a4091370eee24fc02a856b135647ac44f802f0115527649989a4a9371d5427b944b0c8e207e4a8881f282326044d1477b84f60ada053d2030ef613fc3af94112412029c8df82c923be210490387db10ae4f8ca4cc02f0c3651643f8888f911e2512053c77b282248243af84ff240609ec15b82b507ea1334a4991df270e104489b8643014e4f8aa49c2db239e51bc3dd9204a8231d7c27f883f23be0b248df827b056e2656417853e8a1724fc4d5889f28ba022a053c1d700aa3c2427a802f0116227c44e89ab135224fc46294590a1614340cf92070b3a185430e8139209a43cc02183e1004a061c05382210911261e01794590fe72074045477ba40647d427b87f30e961d843ad875d237e4814904827505921dec8ef8841240e18fc3ed89868fe70164a4b91df107e2104a499209240e46fc3aa94710c7e1f6c42b894b12a226ac4c0899513461fc43f9881b0c2a186c30f83bb080647ac879913700965042a4bc2c905b646fc8e7827b28f60ad2a4ac73923d5524602c84f70c8214bc4a4894f1352262c44e88cb2921524e02c84f704f61d849c382b7226e0fd420f92092896191c4a4894f1352262c44e88cb03ae52460458003033d4f6600d80e2a7af1d7c9eb856b23d613d401793d8a7af13fc29e93d726d951d6a3a8678a7af18549eb548f8efa1e8aa46c41f056d522e3be87b6a6f707c49bd541183e25042a44c933134a1bfaa43c9750ced4f5e30d861f23d64f5c879548591722382a41c2f909114f8e8f5856b0a7520769f1893e903308840c346ff903a1bfc40c54818ebe13fc417883b0a7a481c2b591eb28ff00bca2c547d845e45c2a3dd46f06b251e690285cb214d51de3b09386a8eb1bb48b854738dda19e2a38c4f70eaa18fc297546f86b64dfaa36d1cf06b60ad2a35c4d70dc608fa189c32306261222a34d3351295519e3e49202a8cb1a542dc5463864e037c2ca85b723d600bc28547238012004c39192030e4e0c9c8f585b701bd51862e59204a8bf1084904545d83ce45c2a2dc2750e9e1c02a2cc4f50e5e4f6630d850c8cb313fc2b693d88caf195c3498658a8af1f7c3a1871ea8ab1874286544fa896513c0cf52ed89fa4bb2a29c1d122e1514627b852f033a513ea20894ea89b075c3208c56a8971d54323852e88671da4036853c886310c423e8432a893) (ReplayFast.packedGroup 6 0x262c46594a12995515e27e87b328ad514e0358090919b067c40d949d11994d4e0488fcd801603fa214c27b08524d4a04cc4f701310ae613d82b90475207e40f91ce8e57220c4a546fb81023f3417091df0df60164a3091f48e4745c411781a12912233237dc81f239e02047e682cd237e09ec37d80790eda0ad41ad94668df702048fa8fcd059a46fc13d82e123be207c8e786fb299e44da37dcfcd28a602048fa874d09ee3f342aa94b50c6e14bc4a7898b119625244d4889d129626ac49f82cd237e1bec0388723214e022c00194d68df702048fa874d09ee3f342aa94b50c6e14bc4a7898b11960b348df827b103e473c37d800328c51bee7e6808123ea1d3427b8555296a18dc297894f1316232c4a489a9113a0b348df881f239e022c395863704f60d6415883f50df60682391c0811f9a0b348df800900e21c8ca4954d7a88e45c2a5ac0811f9a47d416691bf04f60b848ef881f239e533c0408fcd23ea15543a684f7059a46fc89b94b500e2429c0eb86410a5e25248b889a9045e043c44e94510006022a20fc27b083e1dac15954b5a26e02047e691f50aaa0b348df827b05c2477c40f91cf0ede269490486470b0a513422b82b106ae0d64a5a54d584f60adc15a841106a11ea636387a8a8c7067c1fa9462934b09ec4d2545589ea1c9ca2a477f81021dfc29f48d591aa138aa69d209107a481aa55c4f729551f863f0869f028e184aa11c0792681189e3139422a9a31884286c4f50a191dfe3b29466862b1dfc18a54cf883a01d4a31d463056151e63b394678f7a4812a03c07504f610a4a03546386b20d6ca3c4723903e473c7e6808100261c8ca319466a60709ec98154ab8c8214baa46c7c12409518602b946104f646faa3ac27b083e258aa30c05700aa46fc89b9303883a258a900c073268526963b5948c903f1f44040d46101021504900875f09fe4c0c40f92011082481c41f92090fb652ac3ab94610102150403086430806206c4d28933119a532c87994751f9a01b42135475a40251843af80810a821574a3a54cb8276073c0cf442783ea109a981d303226d52f627f80770c9e14f2a55d20128c21d7c27f80810a8252ac8df54bb8ebe14ee27f853a903f5184900875f0102150427f881f0a7701b429d481fa976207c8df54bba40251843af84ff01021504a55c0790a75525e3ad8776a8c347d4a5594bb1f9a019c853920128c2525c8fa5475a8ea47aaa5dd1f50aa60202a55d1f5010215042a985451f9a47aca4fc041012951863ad9460a92f4804040854523d61504a3ac7390eed1fde39786210fed22b64d488ac92571b6c37a43db937624ac2394081a402020402883db00f201dc0368073237e44dc7e690a704ea51d441f88412412481c0eb84030eae190c3ed881b134226944c5893311ea228446682ab033e068400180ed011551d603c91bf00da207e7e682c923bd0f6e0408051240247d41ed947500d201ac89b91bf0eb220fc4209209240e1904a3887db0806207aa3ec1d3293d058e09d81cf0c3a00dc0b15475a40202041ed91f51f9a20fc904850b0c7e25244d4896b295645c237dc22d02010f6e8fa84f700a2477c1ed806900d6019c89b91bf214e0fe43ac81d90c8214bc4a7898b119651f40d043dba3be3f341ed91df1f9a014403a8071226e429c37d91f50c823f340f59475000645c4a2386ed119a52f433c54758c8207ac04588a3126625d4a3a54958e6a523aa3dc3f50335513e38a87b68133191c1fe944e810348040408fcd297202629c0d33729591d5627a81e5299918d627a94cc884f00f40494099884e02047e6920123ea13dc04c8635012200343aa947728be46fc03287590a5e252c4d5893f292e2104903475581023f349008427013218d4048803d21e647d489b8063039e525231ad1f501023f349008427013207cc89b8063038e525204cd1f523be51ec9c09137013202442bc803d23d643cc0f287550c6a46fa9c0c063013202449c08579007a47ac87981d90c8252faa3dd1df23ea071ca3d857923d652ec0f790f322e218743aa91bf2996482441d86f7240e0fbc31886ed078a37aa3aac4f704f61d8415b83f5085248243aa863f299952ee8fa947b038e44dc03186410ee645c4a398753240a52ec3ac91bea97745c437686f723ea44dc32091df04f60adca59946f09e2473c26e8e2aa8e713dca39852ea7030fd41fc9380a8f7071ca5d913703de45c404a803b209a048408491cf214e52048df947b29a152ee0e38063012a003c020803d23d643cca5d91bf0c821d8415b83f5297d109e0408fcd2402109ca5cc4ff0ebe15cc29d54b784f6258a9f1c82f086125460f78096884f02047e6920123ea109c41f88412412481c3aa863f0fb6254489b9477237e01949f19470a92f009c020945923d525463aa84f700c6512c4a889811346206c1fa8403270346fc13d9380884f47d48ef94b729721dcc2bc91eb299e46fca4b8427298a18d2a68d4cb241118d68f591df21e61874a6892091076481c1f783c5186618c6318868d0c6953463ac84f70c7e0feca6654cfa3be525c13d82b70852482431f875507ea109c27b94c7299b187401b867712da25cc4d58981127e268c28686fd103552e68fa94b7084e477ca6691bf012e00f487981e5297220ec90494cb22e153368fa827b0ec20adc04b84290082))) (q (ReplayFast.packedGroup 6 0x2424b1c4f72895256e0a193f292b34ebc2d349578bb64eea10dc201043508c61018230846f080c11b494d8d8e4c6242dc84f10b50a36139828c843b080410e421f8402087a10bc201042d086610082188a1313d4284450f89ea143a4a4c43925e108e61018238846b080c11a4233840608ca155c275055514be27b852e8483134c120493b8ab65222474c93b11d1237649d88dc9267260c4ad489192662242451c933114522364c0888c928b26044b9493f9326256247ec99311f922de4c988b69237269c48d48fb934e23ea47bc9b111ed22264d88888926326c44ab48ff937623fa09fc9bb027d248e4dd8922925f262c4d048ed931623b2177c99f05dd23ae4cf88ea914f26ac453487f935221fa380c9890e011a264bf8688925b25ec34448ff92ee1a2247bc9790d1111ce4988472917b24bc2394889925a11ca177c8ff05dd04fe45e813e800f22240034887910e001a43fc87f000d223644680069123224400348cb8e2a1e82462c20728b9230635e93fc8a17154c285488589fe50fa280c5012731207e36b93b4902b131c98d45b589fa16d228fc4fd0a3d1eb603a93868eff1d849c74723840e4b5a0a5c20b02950bee13e82fa856709ec15945938a02164a111c2070445089610382248457081c115429d84f20a7214dc27905350a5e13c8296853309e414c452189fa1482293c4fd0a4d14f627f853c877309fc1dc46138a06184a14ac279052908f6104823c84870824121423b841208ea291c4fd0a4510a603a84288df71da4a5e463b80ea51da18ac27d062914fe0389480867313449dc42b180f24cfa050c6c52625017e02f8065213902662d7852281030ac419c86fb014201a404c80810ede0244020857c8563026437d88850141026619c91f5013201948df80a10df6020402f90a700d218ec081c27b020606ac15844278346009219cc0a10df60ce40e38069295e531a19cc3390df602840349355067214fc21391de8a7f518404044278df602840f980691e12020404b8427008200ec87991eb209a18748b8855b04223154a2e8bf0880307cc4424339867246fc3b680a12606477c29f827b0df60284034808105ba51b219cc4010df600f4050833900d20242200c0a1272a4824040874f08021bec2b691eb09ea150427f806921e6533431b877e8a7f524c902440187ea1004a5b91be88670f5c24444018672100487986fb014201a4a62440181424e5490485410df615b48f580810e4e13d427f80690c3a52244a2893f130226ac4c4896d0cee18dc40a853f28b61d943d692048673020405086fb03e6232a050c0810df6028489b833900b610cc85342b580d609ec1ac82b4867310043914333866611e419c463d829a07e2200c081226e100402d90a701421bec219c27b00d6018c8fa876d0c760ad2200d137129a44dc37d80a1056e4824321827b0132258c1fa806b080210cc2a0856d299247aa31dc35906d652348e7440181421bec13d809912c60fd4035876d056e482489b8643010207d4879949d23d608562b69364814344dc4a69137237e028440f4213a8b24cb433d40a180c2026437d806d0142531c03080990df6028403686fb01224e048b840a18102018404c86fb294215b48f584f50a8201b427f874f04ea3c2c78381f521e645c409d861d291200dc4a2893d128626044d4898b11ee21fc46288c1000e52b40af809d209a085410980a1214e100431d84032726482231dc06104ea0aaca07819a880318dc0ce822d01f9028e0369342814301841179447014602840cd863d0c760ffc200868908e625244be54a18df652840fa90f322e24e04030809928ab01b404a53818df6010401d945523d64e0482654558df60204013804123d6156ca2a54a18df6018404c806d2942100c904876926c952860308433813210cc37d806d0102109c04b90f3008247aca4ec4f50e4e156c4c3443389fe10cc37d481fa26e46fc03087238102477c3919460886718dc321843324111c8e40f827b01321db437d806d056a0d64853896307ea44dc8ef81d9293a48243218722a93b09ec04c876d0df601b44ca8962a9271ef4040432d865a12224cac4ff1329522601b9454a8e7006c06d545f80da4f5e3b29364a5ff01b49aa52078efa1e7a04cc0992962481c89b86fb007a01a404c81c70121481e4a68098933b133497f48db91b611cc4a4c98312610ade03589a481331bec04c82b722e247d40f791370c8202042a8874d28e50ade04091f50aa21d3427b82b7226e19044ce42b7856e02048fa85510df602643a684f700d20504a2f899c856f0adc04088cb8596477a15bd1bf0df601aca628099856e46fc04c90f323ea1bec465913703e6481a465c0810aa21d3427b86410a5e25244a789a9131625ac46586772996187c20194d2a40f02048fa8551013243cc37d876f00d24f5c904883d240e187ca448041012152262be863118a94f5e040855127ad233620188cca8f3070400d80fe856f0264879808123ea1bec03589a52412154431f9471129e262c46582b707ea1074a659136856f1bec035827b010251e415b54678dbe4e4204cc08123be0264a30c2cb237d02668fa808123be1544879874d09ee1bec13d806b28ce44dc09d8641013214bc904894f0ed65182a33d1f50df645c403580810aa210a4a609208a8c71d8c3be871ea8c3) (q (ReplayFast.packedGroup 6 0x403589bb11e1471698086eb0ae645ca4ddc081000201ac78391fb11e70004035934091e34d048e64005899213ba000c081000200143ea909e8003512c00048178eb6522a000c081000246f403691c488331a4c31640018a86001420c88170ae6473419e916f01024c04000913503a6031e11786f718164ebc61340018a86001420c88170ae647ac8e6833d0af247a48b7808100ba4ed42a080691376077c878941b26f608b41fa842123fe1d5c15588f111e64cd4a2280f50002516406349bb80d2150c2b9857923d2020498085411126531487848938c3a00dc2ee90ac902f001404089bb00da17249069343058e1d948ea44198102171c2a18081083202348e291bc8833150c04781c7000a1504040827500ba10640f981f5102e15cc2bc9301226a43c48f493870276187401b84f5112642b433d820f0b2a25b406e809d1105205e0028081137651dc8f844199e1215cc8f5405f8276511a002c543102e15cc002909d214a017c3ac8418a15718740e786768833150c2b990a50a820204844841920f6190413790a3a2ee14ba20cc0810a8642243758579214615cc852854100d242ac4bb9023006a166498d81e903be428483b937b0832506c8df842125d242bc34586950c7e16ec723531b80d23a6485686150c3a41dc01e91bf028206045178a3118c21ea401250ad8cf64cb428450ab838e07bc83b80370c3a19ec4b6896b266a4f4ca2c9471215a20ec85740058a86205c2b98005289646f24a0d17704dd0016a25800491931874284426f8dd6074c33c40c7908247f2002c543102e15cc2bc91e90a820204063916f2602045c002940f12ed00168b7811700ba071c9e281f503de477489a83f92636232499d822f127a250445680a711d6066c137800509b242ac07a48c9845e0004001819b1192511447580f504de0cec26c83a6a78b43c401b861d0cf625b499a94590a1a14248fe872d0b2a47e419383a901c21e94252885d2599031e2a188170ae615e48f485410102412c2cc809f021a45bc98080c7278a00f4048940f80d244d40e9822f20a14f16825810d013e1664063916f006a01740fa81ef23ba44d411783f926364cec49e8941115a22a407a80c906760bf41d1533ba8b220ec8fe531b88624e045dc40c7a09600d4878931b0c3a031c99d8508a62713442445217864e0e8a40bc817281d45de9b4894ea27b51c431f9312902f205c9e250f98d76217a855c33b074d41465a4933f1669205e040806d102e471484e481780da020440b90a90f7e517485544138826070240bd45b0a8615b40368541010247c4a3b897721f2483402e85c926861da43b2913d22ee485c82881d3045e100c32191f5102e068287cc06d12ee13fc87c803d26f60504a0d841925d24d0c349868b0d2a1c4c01280af08f208a4a1593bf27370f8431550f980da25dc27a805d04ea172490693430eca43e482880371276043404f893d128221fc454939b029e179420d54818dd6077c20d54778a8601b42a0808103e607d402e85c926861da43b290f9227a485c20186431341224e449867aa3e3150c2b6806d23e20202a36c8ff11a5518626384ec8837106c49d545d8eca4d0aa2dc06d0102172490693430eca0b2c8f2412d825a4222a2bc6b70c59514626b944d8dc64ba28e2c5c926861d948e2520d8b924d0c3b2920ca3e317249a1876523e147d601a91f4a897171c040543f8e5e14326ffd43f1a5e063c6ff543f83260644689540fa1524fce3e78080a78b02042e387cf23ed4eee32191d8a773010439c8522a76b045c08c9168a75f134c11d51cf8476133c26993789c771294966454d899208ea2a1d2f10a9a42942a1907b0c82473c04090890dd61bdc71d5357806e5162989c94f26d219e22a6d2f1239e150c04093570a9a045c1179313267e2dbc697811726334c648b7539980d60252784cf0923c246ec16391c8a72701ac783538780b647a4825916f21e246f427a8035013e04ec4c0827513614e06320864323fd4d5e2e39134a67f1b7411e531ba09645bc10890f0a63319048915313979a171c980c6eb22dd47ee2e485c723f54bd631492eca5e301b429c49a780da269a2c8c591015d4b5e782869ea5a751040035137a66a142262ac7350eed150e62a80690a86269c8ef803d007644dc0404c5580d2150c4d391df0082315404051eba37a477416191cc8a874b4c04091df008200ec2a1803d226f44dc8f550a7a14e422408690368a8701a42a152d380d214e22a1c5390a8647dc2ac91e8a4131f4c3e3920ca40b4b8427551f58b324f123efc84d0fbe212a8f5d0890a9b171c8b745438a9a150c8f651df80d202528e7c5e1010146fe0a0941b0382133c8b8c6dd25d144de85391710b8e41dc89b9022a2e3412c87891378dd608445e68b5921e71af411250a7822e048c811504d8b8e17148554f0b8d2618ba784cf0923a20b0c8e04f0985960b748dc4f0786b6333e3b3938c98ab155c2a591e8937747343e991f69363248400349ab848e333a4d4c76d0a7904b608b812d213d269e3af853c930f073c4c347e1a6121f824d0c1cf297d040e0378102933f1d8ca2b499380c651424c5c55d2931262610392f49307126c96942b984120ae24c0c1df295925fe031949a92fb154ca26497b84f64d5a4bcc49d2601026627e809892ef00ec048497380ce) (ReplayFast.packedGroup 6 0x46dc95184db045e10042788b6c8c7b11fc19a4401847608f499f84c90dc22efc5e386631789048e0e38103250a042c04f916300b602c409d80310c7a46dc1088123242a0ccc13982ff13aa03140afc8a9110d048e8b1813b007e13cc04a92cb00da187c95d865702be13dc32089f51361040e200924f27264b2408190d10246333a6d8c0410aee0252137c7470531048e200924f27264b24035812320e600ec04a85730ae24b1c3df92c28247100492794b707ea01ac09191210206434404f803104de15c44d48095013618dc020803f038e06cc957921522c613d4139805b02764b4c0cf426f82064344961826f0803040c86890a5258e10042bd857320ed23ae18f8298880323ac0348095080200fc95182bd242923ae85292c722c623ac0919121039e04ec6d8810321a21d643208993045e46da852cdb1024644843a782cb05824a8c90a84f3007e4b2c30f90a5257642bc8b181cf226b224c320888b9116253a395c13b013e00c439550af80d207cc04850a580da02542e1c56d0ae2170a395c4f70e56224a83bc9412575414601f82949b6315046d892c70aa2156c95d92af00da527a6d8c5410206434402e8275024644846d892af0a8a187495d806d0ebe02543bb803f00761cdc90a9073259618c41e3809f20a2458c20091b707de04245d45051806e13d409d89b102c536c62a0810321a21ce4825949700da4b24667c5cb25752f2e2e390d0824700f40919163137701a40f780909283171c9614123a36e062c01e810321a208bc09192c312824aec32b864113764b1c2bd93990136493c0fa92a308620fe468c933f0c0526ee4a092bb0c82062c32b81232586040c868822f03a615443a688931326252c4a78003266a4da44dd8577255e1c9c9ea859526e926ee5e58d2f0476134c0788db09283048c961803d00da26ea091c12312824b1a4c0c06d12df15cc04a4941820643442e388eba5761d2e03694b884df493c9c985c92591048e2b086eb0206434408b85d9045e074c0c5803d20a207d495185c72576048c31b806d012a15b42e181a1a682493a091c06d0ac2040c868822f03a6016c137896b014e0b2c0d0924f07ea4dda081c06712de4abc020904b012a024496385410aee15b43a592c32576040c89081ef236e458c32089411125040e033896f255e412c96388eb20e6010404a856d257615dc961810322c6195c32091b7029a048c375821117be43cc5af410380ce25bc957904b258e010404881f325460b2c9278359020525be03390770a82429495190af249e44d404881f503e646dc8909163199e252c4b789431242260483988eb258e15cc95d8759112525be85292a300ce44d404881f52242187401b90770a8224ec28692c70e6625bc90a4ccfa14a4a8c0339135012207cc8b181f5224246dc83b8541266a22fc667898120e544d6857924f20ee019c005803f242a0b0496385730af64aec96185c501fe0d7c96450afa14a4a8c83b854100ce14fc15a8359258e1db49bc872725760fd420e916326a6018c27a81f5224219044c350a580ce3de48579215007e25bc96382cb249e0ad41ac870326f20a6414d83af063a0c4424484cf020125be033803f012241dc2a085050ae615ec39d92bb25860a6414d831f077641cc2de859912de44840f791b722c6195c091864117a525be01a81c70c3a0da44b78942a0ef019c04a8027007e00f401d9215224241cc3999077214a4a8c857c2d7057a4b1c29f924ea14b10048b191b70c3a260499b850ca0ef019c826c55b258e155c2a292c326d64aea4b7c92112de0592825c0410af20252667c0370c3a142428685950e66512418f92148e971d2c3a782b5249d26ee2b8809492df08448db48f382e212ac36392cc91d7019c05288c90f7a4b22464c35f01fd170e96192af05820b2c90a92a3007e46dca40912103ea02422dec5bd0d1e170a1b4c037119104b61b5876726a1031e1b58cce8003000403580c7025a4d04852412d86d2031c0008081209a4e4c096489380c652aa2a1c7fb0e3d0da606380010a86150404088f3214a23ac449907b00c619041b482b7215e258c4a79441209a01ac3b3877b07ea532ca62907686d3031c47990a5112641ec3208081000223ac85081d9209a4284035876727264e3484f836929864222478c7db28b2206c497894291d7031c449907b11e64294000806b01021904826876727264e343bd909f06d20e3c1cc8b89178a128c22984e89127031c84488f3214a00040408429215e1bac31f86f717bd165e2ca879e88471dac9c6432d85f21c7a15cc73d109909c640588090a4d031ea2580c6823318a429340c7800226ec47991f7023209c406391dc84e31d848b7806b0c760adc8f540c78232000403589bb0102150c8e288f323ee1d849c6833b22de07a413880c7226909c647889bb0102150c8e288f322de136c0f48119000247dc3b0806b0ef64e34266857923d23c142a0842323f60d8c449848921e200f48df8c51094a1284a154119800226ec47880810a86471447991f70ec201ac3bd938d099a15e48f4811904e213848b74271a2de01ac2a0808104e244d415c822f23e109c60e38f0503de108c878861d006e19ec856896f0b2a16642cb88eb209647e4138820f01c20c6c19651f18dee2dda8f5d135057208bc0e99381181126ee04087d311e3)))) (q (q (ReplayFast.packedGroup 6 0x407416682df05b2493c9429215009a012402292af224241cc0ea92bb0b9643441ac80fe83ab1c9c003901d0abe0b6490a82df250a0b8495182cd249e3de420893030eda43448b194d500a6041c0e5831d07b2022c14b889f0e8a4cd4a6892ca81334b24003901d1ef2026483981d50652485427292c7059a0b8416f8555249e4a8c94288ad2575139619492150e76105e2a08007203a154c95d83618ebe1dda194c007203a150416c82bf258e493c19492bb00f2230a194c0070aa640720eac007203a0d8419492c703aa485415f82d5249e4a8c31d88a522c50756003901d1ef21cec14d81d522c6139492782c9082e4a8a272c075118d105e003901d07ba078c89041d5800e40740ea81cb25460f748904329800e40747bc82cd05c20b7c16c924f25464a1490a832911565354381829b05320f4418883510912105c9bc4361800e40740148f7906c24aec27290d100a6041c045889f114e170c96382cd05c20b7c16c924f25464a1490a88ad80f21db4a6a88ab863a0f6414a45c3800e4074083809f0b86485415f924f00f200c62e480308b871d7c003901d00521cec14c82fd019216542e192af0b324b0c454c56f0eed170e2b5852289cb10440e892c6882301cc003901d059a0b7c927938b25090d86003901d1ef2172c86881d1258e0b3417082df05b2493c9519285242a01c41ac9379271a104420b870305360a641ec835d862212220e8c007203a3de40e892850a7e493c15f82c9242a4a8c39d829b05320c7418883d109120d7427283a683a3001c80e8f79058a0b44927921500e2231a04cd2c9000e40747bc8099242a0b6415f82d105aa4b1c9279285254614fc3b090d103a20c8c1b094d486af043c8db41d1800e407404c9215057e493c168928505b24b1c29f90d105aa4a8c31d9163259246dc08781d1045e170c1ab823b000e407416a92a305a24a1459a8b6505062da422c83a88b8714fc2e1937e914b07448db45c3a1a20d8603c8cce8133001c80e85c32546026492782cd058a0d822e1c007203a0b6c1708361a50a4b1c18f805a81334b24003901d1ef2026494282df258e231c194c07900e24aec2e590d08133026418f829928621c0c38283d129aa0d4400982b305f6105c244426da7c2022a04cc3d9013106863e89284833b00fc0cdc74505350636345865481eb069c0a540c5834a4fc202dc73b053100ce117809f05fe00cc02d8211018a229445588ad11da03d41bf826c82471a4c3784031a6d64b0a003c031000d040e1088b4e80bf1874286403180d2040c9428f790062485401f90af25460b7416189b080630b4c15d82cf258e493c31d92a2800f001c839803b00624aec036805f12de4b1a04cc3290529017e01892bb00da017c31b81a10c6e0264978405f82064a1402f819c813301b42a085c280bf00c495d806d22c6048c868805b000e41cc01d805f0a8215b495784f50e4e0244a5b83f5130e272c890405f80624bfc95d4031a2c6048c868800720e600ec0c680312732493a018c64100b600ec08192850eb20b1c9638031129e510416192a30136071c0fa91b700be4482018c6410a5e00c42a292c3255e1ce404c418d82064a140c692c703360676163924e833715048b1864121a2016c0c692c70e9a14bc4a5933500d62f2c9618577255e24ec89089cb01210636868857b1281048e00390730076458c081928500ce025404885410246493c030818d257619043ac852f12964cd416192a303ea448415d819b242a4b1c279857925964d5c957418d82064a142b982c7258d048e033800720e600ec04a8103250a031c9648123257615cc3e092c68247019c06392c9000e41cc01d80950a8202948b181031ef2018c32087530a5e252c99a8123258e15e44638761255e48549c6873300724f541b0859501be4fe4257833082474b2408187c1250900c6320854b0a5d001e00390d10062019c0588103250a0254020803f255e485419982ff209a048c5c1403182064a140c692bb0ae615c401892c6831b458c00390d1031a14a43208657033a066c963419d816215e42bd92af258616f42cc8bd28337019c0819285058e493c06387c1259106360819285024704848db40318fa64b0a003d16302064a1404f810b024615040c6822d000e066c01e80310121066e02d8103250a01b403592bb249e19043ac833d115e14ba018c0e702064a1404681f5236e473c11d92a309b6493c26984c927d9001e1168103250a042c04f9163224204ec0e780311152016c4de89c1000e221ca2094450336067407a83f50c820cec19e92bb0562493a454d12102064a1408580e7016202348db91cf04760844927847509a60cf41118b50831b048c8b1818d011e02344e59121027600c445449cb82064a147bc81f525460b3c16e82c3242a26c696388c7249d22a604681c702064a14085809f00b602c44549121236e08bc10889cb139e2d3400390f3118a51045bb8b730cba511a463c7610e761dec9c6829b133a0a62454c1c700b6040c94281f5236e4a8c11789cb139e0b741618883258e493c463876128f61dea0c6c12302064a14085809f22c6016c0c692bb0cae19045a381d3236d10063a3829a831b02c42b685730ae24abc96392c30b7a13d401a859923ea27ac5b88b43127a063443f41238136040c942810b01ce458c091912103ea) (q (ReplayFast.packedGroup 6 0x53b443b84ed1a62129425086db18f6341443892dd050620a46968d130fde05741d6948d10b553b626586b5209a31ea5b7c90925aa087a53bc7450e82219a53aca7516de34c253ad34b1a3e29dc53a895896df4d2c68f84a7099613b422f8c0304ce2dbaa75c6c1094e4d42a74c2e906fa0c32a73c78f0d62216aa6bc4b310c9533e2598226a88b246c482534ba69621f4698541d8bfa02022d2c58b0b494fb639e948e9a570ab4a0e44159a5610549f68d3104d62dba9f6c4151a564d2e36d86f30d7621e469951fb8efa1cf43cf4d2b882a34ac63d8d1f0946132c2768b6f04b2117c6014d2b882a347c20a8d2b18062dbc13394451a6134ae6958d33094652745f84d2b88be4b64695934b1a5a1aaca6b8d050fde12649f689b31236128ca67814d23f6344c1d6843b0799533e25194cea9af128c22c8171299f07fc11181f90076477a9f6d3ed10b5105620a94d729865354a6754e5875e0fb2a69c80329a5538e43c8cd0a9c31cfc29254d78492094ca6b94df84a6095c5e654dd8d763342a6dc89f0115536635d94c8a9af2d64a6ac6bd2991534e25886bb10c553462c5859ea99f33041238bbea99b21dc70d54cb82f218baa64c6db0de5531e3c4859ea987386412a8bbea98308e420494bf924e238aa5ec767056552e6307814aa96b0afc91054b188be13a2a25c6d7289552be26586db09da20f44384415a9561052a56c4cb294152ae26594a38946528622f84eca93f132c251949d09dd26ae4d5825504962d624d5c9ab1799527699386c9064e2192a4dc17107d95266251933b873e4ceaa49c60b0ca552364d9891b079d101e1508406a9131aec98054478b16174a5f8c45f09e12d062ff86f6882b128ca2394771682091c12a8bf118b2081c90a86bd259a128c26586db062621c427687e702860f4c20a83b8a903316412a8b40a8f72fc41238b40a8ef128c9c3545b869e513e4888928a89703cc11c544980ee4d3aa23c24d048a2d641288bcd288b1af496c86db0bfe1bd2a20d35d0ba550fe262845509d1503e36e92eea7db1e2469548bd875a0a8445e891106914f1626293c4a7c3131425393c588aa13b29dac7690a6d4ebe0aa821aa71f120c198538b89d211fc1985387899613ba341c6830b494e0636d92dca6ef05f4966537588b613c29abc80510c54d464018862a677131c27753378d7a38ea98dc3ad07b54c4e48d83cca6031b6437952ffa592168297ac4950d56030c975c15d043d4b7635b86f2a5a71d8415952cb922a2592467c8cf03d94b2649f88d8a58f1da429d52c3936a24fc2d248cf9172233a95dc4c5089a4b72957c04905294a8e22a84f0a50b225c2e7524f8e760a5a90ac6bd2661483635e8228a3ff01dc29c51fb898a114c27651f1916e23928f5d3e10a5d473e30e867b26d200dc4a1805ea38b07bca0d51bf83ca187401b932f0a1946de59c80f31669269e2b989a6a2df01bc975516382860ee2096c071025906e6096836b03720412890c34d122222f2879c04301bd434626b86e310e1429624a83ad20ef12fc1748889121a0df41a650738db621c280ec07327ad27d63ad938e86af1884a1f41d18ba6068644b892c806319044c94007834200c40638007249d031e03880c6800f0684003901d059a0b14963928503a20684018800b001223220d0c007203a06849278357057e27d40249214a09b12942764bcb87b6240418649f586ae06849278007203a0afc16482cd242a4a8c45292c693831c3ca2749998056157402f49418e8a0a5a1abc007203a0d5c95181a10592493a455c73929450d5e003901d22420d5c96381a1059a493a20bc74712810d5e0d0924f000e40741ab82bf24290d5e018875b000e407401590d100a61cec20b88412596078c30f83570116227c450933526d2516433d92af0dd20ca49614357800e0d5c80e41a1800e4074868805313324a1408881a1258e2f2c95188ab0c7621048b192cb13ea44840e582d1242a1dfc2a0808b113e228430f933526d219dca2c8641138127d60d092c717964a8c4cc9285000e40744fa8ccf809222925e5c007203a266416d928493eb0b4490a49eb8912272e3f183b893834abc2b592ba9033010c40c43e780921d141f3829a834326640d049bd8e8e013429340a98152140217dc78305f52666018835b0ece266c018835b0ece4e3400482b3000e40747bc899925460b5490a829905360c7418889b1875e4c4a4ccc455074d25c61ac83a292df0f7c14d4941809a1492476c04b25e922be30488ad8b4a24fc49648ab800e4074013802d0056485489088a58e7622161ee829a8b8701e44cc44e580ee230a208c75f08210ca62ba877683ab163c3c24099875e10ba018d2c9000e40747bc80990012075496384e5006241cc0229215057e0b4416a924f250a4a8c3b094d509ce0c8c1d4403183aa4b1c0138009000e40740189285058a0b6c168811d249e4a8c90a87610c760134024877b22c64abc89083f500aa072c09d808b113e227499a80a7033e18dc19492c312e2190495d43298b8a0ca495d403183aa4b1c0138009000e4074018924f057e0b2490a92a3009a012495791210b8600c49278007203a015c0f1808b113e4cd4a2c88412595170e003901d023646da208c56f11090ca69b592c30b320da2018c53f21a2172c01892ba83ab009c004800b000e) (ReplayFast.packedGroup 6 0x11ec026832f0a3d166e79885c71d3914c62438481041a08243ad87610ebe3ce41b78f2f0b96166a28fc51f0e6a14542ba856b1e623cbc2e2948f1e71147e0208e6100961a4434d85310b5a147c3d288030c5d14c6798856306530824081c4151dc9013e243847b066a0ca40818f371cfe013c79680411cc2012c75c81e3009a3bfc18282070d2e1a6c16c82d5057e14c479a8f2b1e32269431d87611e7a1954767877b0c86324c60b8d8302ba113c6ad4531808239840268eff00961a4434d862f05b20b5479a88411e55013e0818e7f1e6e0ca4013869d040e1a4434d85050e5a16742e0804f060a3bfc01f80491cc23ae4316855d03c6266430e8c5d128e334c71888a30176022c02c805700aa3cbc78c8ecf268214c40d9877a972b046c772404f8d221a7428285c1020639fc79b859d065211ec2438335009e012475c85050d221a6caa8404f8d221a7428285c1020639fc79b859d0652009c23d8487066a3bfc1818e61009e2e547308eff05aa3caa5cac59d0e5a2e540e381f11d9e3b942ae805502361fcc9ea4b958b3a082460a82bf1e322e540eb8ece8607081c647803d1d7208447724103865211ec24383350f9a3a34aaa8e6d007e0c0c0815559824a16645c241038206555e9948eaa820700f476182070216040c77a4033839200caaaac7cd08f6121c19a95550fa23db2aaac2d11e1e1cec16282db052e3c947a4876108a21deaaa9c09f02160322aa8c62d0c3a35eaaa1c4850d362694aa1554d84223bcaaa1d53f0fd55506aa0804d00823972aa0ce65007e3c0aa21c41d2885524602a81cb29210c0e18195411d190c0e17f83031e1d0d06aa18341067a3c9aaa1c69d0d2e1a4434d8e9b067e3ab254ec20d041204122cdc1051d390ca623d8487066a1a741058691041a550c79b8e7f2a9a3bfc2cd85bf0b8213f4012827b1e321c4c38582c106523cd22cdceff060a082c1068a9d0b3616747988f2d09fa009413d870b1e32148c2bb954f857e3982aa6ce7f1e6e11ec24383350d3a082c1038691041a09e49b980250b823cb42ce8a9f14a602ec4f8554b8416083414c82790e12009254ec20b041a2a7454f8024aa9355142bc9547aa8e0aec1688e5eaa8f3bf41628e5caa8b551416982c71df9551678682bb1e45550e3e6847b090e0cd4aa1820b041a3c94aa2802504f2551aaa2c47b090e0cd4aa18f252a8a551e15d8f0eaa8b1c2414c55438d3a082c348820d04f6009427e87090b821f34746954305323c3aaa1c20705fe2a7c52080bd13ad55061808e7a901f1b04256880e911718fc4459470aa3309aca8c553f87be0a5aa9ec0c3043954b628184ff0ca54b262ed86a501860874964952caa771cfc39e862aaa731e0434f553784fa09ec1b655358d524ebaa99d32700865412a98c26304d22ccaa97c60b0c5954b635285a4aa570e340418136aa53161c2bf875f2685549e35482612a4108f637081ad047925a644b8968aa4b1b840d6823eaa47133c0db823a861f1a6434a865486170c3c233830aaa43126c05d821caa3f5464a8ecb5704962db2a8cc26104aa31e2a73ca4b04c22792a6fc6030b79152695590150a924acaa61d2510aba3f92961c6c3100654626ffc6bd0de522f635892c329cd105620a88bd1bfe537ca6154d78d92535aa82c6c92a09546e36495198966218aa8bc17107dd54567e8920b059a470aa89c73d0f42544638a8810aa0f1b24a8343cf88de0f3aa87c4d52a03209c36f8870918b05cc4624d2f895634ba6ffc415117a54046ff54e38c1223fa6ffc41529aa538a41cc8391bfd543635e93008c2f185c47f54e3a9b2538c660550b8db6542626a8872a5f71af497d550782e25412495c6bb1255541625992ccaa0712cc99385b3273d54061238249177d53fe26592caa9f71aec43249ab8ed60aca4acc7ef079910564ac88bd082a53d44d584a529f553f63c3948ca9f7117ca5094f989e253de26383a2a9eb532437b94f38d7217faa57c4a70d7652bc43154f1a9d20d344858900a9bb1af4a6e54ef898e53b625394a0a91b129c4325481898e51ee25294a0a6971b64379868d0ca94b2e250845909d93b2e03893789bff06cc2174d2f82e2088a61ec741053130be0798bb3869a4b2c2e94ba589364bd43f788dd1372539a5cac41d00ea4d3a5c1c4a109d92d66673834c92b3105445e8959049a2e0c1c788bd12b209345ac84a5278a30bc5d984a5045234bc966814d0162110c0c78a19187a2e545d28d31898e344e22d84ec987b130417482a1187a344a697c7870f1621945e74d1381e60d1a61ec90d121e240c49394e908ca1012617c251049a1af45e64c1380ea4de24accb59117a10544ac94809433125450c4959894a1af490a92cd016205346098d13278a30f41c7895918b6127450c8c2f1a5b116c50dc4cb09d928661d6843b05060f24a22830e92b3286c50c89589a271e1c3c5886518b52d665ac88bc9a0b1d0414b4cf7905221c25acd47b049a09145ac4ce791ce244a63dc4a52789300e99183ca94eb1adc98048bd882a29d4699934b1a3e31ec45e84c710ee34c422f86db180621c496e88271a5a198469748bd99ce12744278cf705d20df426588771a62115422d845f0db6169c6898d05180621c43d584bf0542107c41383f3117a37fc7654c7b94ea34cc20a8ce70f1612749a58d1f0996))) (q (ReplayFast.packedGroup 6 0x29641978aff090210442a0877f06de2a72208c411041a082c23d848714b20cbc9b98e8315fe040c240897d153a0dbc3b08ef90ea6016402a8ed50f5a3a4616d8f408ea73a4444e93d31dba3d5c7a7875328e2224c7ac84291da53b76748889d27a6227c99a947f1ec651fca388f7b1efe1d4c21488931db93be63b0877b04161a5c24084850d360824420883b07ce10bc32881ff03793a0e014802f1d053a4609381e7011525f6106820b08f6121c52c832f26e62bfc0818eeb1cf20474748897d12964cd416d8ee9108251fc77c497d9dee10447778753041608244be8637037a19047634e9188223bbc02c820d04164dcc775802f090e120410481c70116227c99a810506de1dfc9b0845728fe07fc1f38ef89cef3a0c7428e911cee01649bfc61d11152966081955514b22bfc243848126fe55869948370a6ff2bfc0818a9d26fe0e3c5bd537fa6fe0d02aafc2d105b63c02aadc6970d221bcc301555595fe39bc3e28102aaa311ec242924f2a9601241f651eb88f612143b0924f2a961dec402804908a20fb279ec7c51cdd2bfe027877d15fe47ac79e5543805a00a473d51eb8e6a1e8423d869709021a44855c863107621c279ec04f15fe28240818e6b0efa0b1416882db1e463c347a3827b0ece1d04aa595431e5b004438f4aff809e2824243847b065e3cb43be874115fe0834105937304f2082479d8f3d0b0610547794f3d8ec613fc9a188310e3d3cb67968f3b8d2e12044384f2d809e1df423d8487065e1d04106820b26e61a44242869b041220fc41d862b1e5a0a6c1f6832903fa209c41481c49e5b1d6c13c801129492bfe106820b26e615049eb85651cce151473245658aba154c7a745479cce151c732455f95fe157c2b28f5095ff39a42ac8e6495fb030c5bd4a5d882a3b7a095c12b023a3a1a52cc127023a39e250bc04b285528263e8810292fb016429743298416081c024818086071df49f2410386063cd40818f2b06520b84730432986063cd40818f2b065209e450b432986063cd40818e7f06523cac23d84811dca13a44be432986063cd402783290ab65544aaa497d83d2082c106897d1412009401f8a1785ae3bfa504c207041228245068249142d25f610582070d221a6c106808f004a13f43848f2d05ae3bfc14d897d1d7218b4108861d14b125f627f8f2f09fa3cb434b81ef07ce05e4767952d1e76190430d8b1a82070c0c79a8e7f009e082c103820d12fa040caaa8afd1e7a2bfc76791eb1dca42ac15b81f51e323ae4108955b004a13fc52e86411e5d42ae02783031e6a040caaa82091dca1054105820d21564ec627e84ff0b0547ae73f83031e6a25f402781032aaa2bf479e8aff04161a5c106952d2157009418190ab1e692bfe0e3820b041207cc2108e611dca0714014811b0c6e193c797874d00b247ac0454afd9e6a082c34b869b041a08244098afd08ae071432884ff27612bf64098f3504161a5c34d820d1d9e19543218afd15fe4ec601290ab84f209ec6c1ceff05823c6257fc1c709fa13fc7968f2f0b06018c44581f50c3a3ae257ec20b041a2bf457f8024820725f41818f350d2e1a6c9d88f19134a3cf4aaf8ecf0caa040c2a0855113523cba081c6430412360c730808f0205360e6c1820b041a0b6477f937300923cb475c8999265a42aaaafc20b0d2e1a6c104955d883a0714981865092fb0c0c79a820b041225f40de81bb083a108478c93b10d361a5c32884ff04160834012955b84f2556a4bec20b041a3b3c4be955f09fa5574012827b1e31557e10586910d360834796939b1d7218b430e81cf144e288c012539b8416081c348869b03024e6c0bf555d86063cd4105820d26e6556e1608efeaaab15042ad85611e5a3cc439f853092fb0c0c79a8e7f12fa4ec478c555180823cb29d8c2c1059a3bfc01f8e6092fb25f4797876d0d2e1a6c901c9a50caa4d0a71ac77d10e525f60138ecf1e6a081c34b869b0a521d342a886411126018c329894b12a64cd44518e351cc2075c4be8bf70116160c28a80bd18bd38d6020803d1e5a24ec75c4e318e1a1e8a6c1c7270e523cb40268efe93170a3c19745318b5a148a181ce7f0d3a082c348820d0606262c01284fd1e5a14c479885bb0b323cc434b86910dde1ba458645319cfe083410583031316009428f804f0e6a14c43bb47d98c36222a298c4ff1e5e15ec730805909fa3cb42a280350a622e5479581eb0fb12e5627f8f2f09fa3cb434b86910d36210441f8f3b0c563cf4328861b0c7e2c6a55bc5bb0f45262e181804f04f63c6413c8eff08f6121c19787190e6a082c10384810d2212143d08863108220ec40188051e5610b479e818707f63ae41e08ab68a3f082c10692028607013c008800f0a3e0c0a3eccb95011514c62ae889f113a4cd49e9947f0a163cec41d8f3c8a3f1cd434b84810a621ddc2b78f2f2652147c3be93b10e3d147e74e85cb1e710c0e28f8f2d060639840078011009e1cd49e78d831c621df438f879f0fb221543fd8f3b0e5e262a718cf390f863cc26c1c75f1b06166e2cd8f2e9b07121c240820d04121d6c3b0836f02090c0e28f804f1e5a00fc01e8eb908f6121c1978e7f040e1a4434d861d0c5a360c79893cf0b320c0c66980bb17a1360e39a86970d3615ec3bb875f0eba3cbc79e86510a8a18fc71a4d5b8af61dda28fc04f090e) (q (ReplayFast.packedGroup 6 0x1f4473547d38aa2399a3e3c0330f8e399c03b8e591cc201e472f833d0902039c243836d0b02082472d822f16cd1f1e0738e531cc216040198009090e081c2408e5b0f8e01d472f836d067a2d44aa382c7058608447358e63114a395a3e3c5290d2e1a6c1048e590ca608bc3208b748f831df43b38481090a1cd47ac93e5104610ba310c8270ca116062c080330c4239fc08d81091cc2019c74e4621824e048408a8e5300ce39d22c0c0331dca39e4085811d1d2e019c72d4559840e08244e489d1049227a2298d3291d2d0cfea8f8bc685ff0cfc2ad82fe867f3d3c2a88f5285ff15147ae42738e121c2c01241259e22172c74c41038e7e01042bb8530816b190458d4033941202d40818aaf0065040e092810304f209ecaa24033824a3a2c05a8103009e121c105847b040e083413993291d523bcc19f8559065e3c3401982ff1d82290401e80248ab3121c1058207090208343a0803f0536147c012838307322914527836d25761dea019c10b2a8a3c343b382cf00663d1c3d68ed6867f4ca4754810b041611ec240820d04223b0401e802501220e640fa84e913d109ce09280b50206013c1399329090e12041b881251ede2a749c48ea90b963d72139cf6f1ea6121c10584810d221a6c1068f2306de0cfcaa282c30e8200fc14d8f47004a13cc1ee8f710c663b043108ab0824b049405a804f0d2e120439a857b0eee1d6c3a941538c2a055c1948ebe824b04940a987670d2e120467b877a82a7160408181531ed61f047b34153816a049413d8aaf009e082c10687c70e8200fc14d851f004a1dec27f92bb0ab2054c2cc827282a713fc0a9455989fe1a7434885bb040e08245298a7b15c209242ac47c7820602d409285810f8e1a74348827b155e16ec243847b065e1f4caac8edd1ead054e0a98f4e8f8f0bf4441881d0f8d220e01f954a903b1f4c17f92088f8f3a1c17f80808eff1d8462a4581890e120409287610b01156677882159dde171477b415f9dbe0b3c7744125a652121c3bf8103009e12041b681250682205c0af82d31d520cf4791415f9dfa0cf474c412582062074240848706da1f1c23d877f065e02d410381250e262a4452182ff01863c145568215279d04960af8103103a0494240848706da1f1c23d877f065e02d45578a210a82220c5bd82ff1e06156478648838d3a1a5c348869b1186220a557c20b041a13f402080249443040c40e84870f8e11ec3bf832f016a1a7434b86910d3616ecaa28a210ae6220e4418f1e9443551434e86970d221a6c4618e8311070aec96b481d8efe040c73e82bb1cf51f1e0af93290f8e121c994869d110611ec3bf832f02be02d40818691144216ec40e897d05fe5562510c481090e0db4092820b041a010428f80250e3227643db834092fb171c74c47d38fa63a2a441c47b090e1dfc197804f0d3a1a4427e87090e2e2ada3bfc15f016a040c027869d090e082c2408691041a09e49b9803f0b76147c012877f26520db43e3888329160d02441caaf0b3220762e38ea08f8f171c73a477f89fe02d423d8207090208247428f4f0b32294c53d8eef042209141248ebd14422b840fa84e88a9f09e401f802482bf3a1c081815f02423bc2208c207041229a451f8245141d057e9948f211d0e02d40818487041611ec240820d06da3a9419e89db13b2009401f832f01020bfc5bd40b5890e120410682090822057c2a78f5b15fe3dac05a836f020a172c75240b582061044504815f016a1d8457f848709021606ab0938c84e709cc742454f8faa040a139c5c51d1d054e2e28f56825718ec76d40b58d3a082c1038691041a08247458e6b1ece3d74014812b0a9e13dc02c85dd04e60bfc786827926e616ec2c08f53199a2be457d80b5004a01247608153113e022c16282db038e072c791877f1e8d054e99a888302a61422139ce8b1cd63d9c7ae812b0bba01642a780290d3a082c1038691041a0b44786827926e616ec2c08f53199a35d457d802500920a3c7608ddb02aa0574045881d0a11057e2088a0902063d447b3815f0f8e3dba0afc103082228247a88e6b02563d9c745820d041613fc4be827b004a1a74103869102be16ec7a9859905a23c340248ec12a9a2d6a0afc04f0efa28247a88e8b041a082c27f897d04f600942088103090e11ec39f9373065e3c3413982ff0f46012c7608e6b02563a2c01382070b2a145428e901d1d522e1c5a789d500a6027caa9815302bd3d464be8411009e3d8c7a84f7b8ff61faa7b1c73509fe1df49f2876d0d3a1a44242869b296e22ac41185bb0fd61fec3cf4f5984f63c9a7a8c10308221f543e28f6a9df320fc32a497d9df2397c2088e691ca625f43af804f09fe040c34e848704161204348869b041a0b0caa38e6304f24dcc66785bb1cca395c31685990c3a3c9c1b78e6f067e36d2793c735090a1a6c3be871f108220fc3f54ef992fa1044081869d04161a4434d820d02560b1416d95471cfa3c8478d9373199e16ec78e862d1d6e166430e8bd09dbb1f1c7a84ed38ff6218a741cf211e3a3bf42cc82ff1ae929663af88aa92fb28240818e6b058a3c8a208ca090822040c57f87c51edd22a616d8f468eff510c76b441195fe040c79e8aff09021a5c20887538eba21d2208c1030822121c57f848106e2013c39a88a9271a0b147938f1f0b963a6a208c47b090e) (ReplayFast.packedGroup 6 0x1a6c348862d0d2e062c32983570b3200a42e2cf5d05823c122cccf0305823d4a1abcec105823ad205ac3211879013e34d86910c5a1a5c0c586531e3e3c7475b80298c8218740e78c64800f08240148f69199a150457f8f55000e3c3c01c8733009e39b42bd85711eda3d7c3a682c105ae3c947a480b51db2224c4a5933500be3b0c01e81f5273502d60f99443215d013e0278f5f00b201f457f8f55000e3c3c01c8ccd0a82160c05a8ed903ae166404582bf05a23c9479b853f06ae3aaa2cccccd00fa013c57f85831ebe3d542a0889f113a4cd49e9947f0a162ac205acccd00fa013c57f80b50b050d5e0878ef4816b001c78782bf05aa3c9431d8f48809f1714003caff1eaa33342a080291ed202d40048027008a00fc024804f1cda3b0c0038f5f0ade3db40f1893b06ae251c45182cd01163c94029938906b23aaa1abc0b5007e39b400480451d1a041caab4007816a00fc736805900923b0c0228e8d004e33342a081e3000e16640454007816a333401f852915fe160c7aa80491d86187473681e300b2009c2a0889f266a0d5c0038f76816b19dc1f38ccd0a8202d47b680291ed215bc7af857b1cda016433b8ec303c62bfc7aa861d000f20ec44580068cef00a47b48ccd016a3db42bd8e6d0ade3d7c57f8f550e76150423d84851eee51fc49e93d30a163de433b829b107e0fb233bcccd00523da42b78f5f0af639b42a08aff1eaa3ddca3f893d27a6142c7bc894326d2186c34d86910c56333c1948f49038e0b2433b8f250c822c5205ac27915fe3d5466680291ed2082c34b86910d3608345108e6d0ae23d7c6ba8f770c56186c6ed8329011a07bc0128ed92a5a02d26edc0291ed233345108e6d1aea2bfc7aa85711ebe1d3439382790a82082c23d8485041a0824761803700be24f49e988931db201a4012870905360fb40f98451037535d666680291ed2288473685711ebe2bfc7aa87270a8213cc7a483e71d8646fc165863f0c823c947bc8b1588523b62510c76f162a3d7c27f89ed14412c5657f807d0ede3334294858292df1d144b74aff80523da458a8aff1d192c560148f69199a15a47af85771cda01642ba8f6d0e9a150410586970d221a6c1068d751e1e4dcc02687471bb63b0c51082e100e201d47a48eab1db2194c4b786410e563ddc317861f1629376e6ba8f0f0e8e01340148f69199a15dc73685751eda0b8414d83dd1e9135d60148f69199a15dc73685751d7d3336014955b1ed12bfe02385af27ed1efe243847b040e083406e80e1008a0cc22ccc11b1de9032e01d80948053032c7558e750f7e00a474680470b3215b40368ccc95633ddc41d8f788b332ac42cc8e6c9563032c57f49ed8416083413d807900491efe0658eab0f7e39d22ccc5990b8b171478747bf8bb21a4434e85b90b323c3c0148e8d27ee00ec73685c5857e0b6416a8f251eda3a0c7a440cb8b323c3c0148e8d0bb21a74348820d0412171479b80cb00e61efc07d85b906b24fdc792803b1ae9032e2e28f370412032c455c35f0201032e0658f5e8f7f00a474680470b8a3cdc106820900e603ec28f835f1eea22ac3df8f6c8b8b16640148e8d0bb2121c23d837506621a741038691041a038406d80470b7116660148e8d0bb21a741058691041a01142cc8ab11ebe27b40148e8d008a081c10685c51e6e0c7c06d45c580ce39b42e282c51e492ac60368e6d0b8a3c940148e8d0bb22ac418f82c51e6d17162e2807100f22bfe73a8eaa9563011434e82070d220834071826f0b7127b62e38eaa8b8b00a4746820d008a1764348869d041616669b985b927ed032e2e28f74805302c44f68eab15fe00a47428f2480532ac47368057053e376c014811f13da3aac1648a211e92333c76180cb00e601bc7af8ed90396022c44e93d312c620fc7bc40cb9bb6333c761873b156239b4014811f041608349b98f550b323bd410881db0116227c99a88a706ae032c7bb82fd2a7d376e5588e6d1e1e376c75fc2d91ed93a16038804f020b0d640824ddb93da3aac0588ddb1e4a14fc03880329bb73c3c5588d75857e39b257fcab10ac639b2558c9ed1d56083410492e48a9f082c106854e93db176434e8691016216fc105820d021a2ac47368d751e4a17242e38f751ebe13fc3b2806d1bb64d947aa85730b323db457f89ed00492bfe01f8afe9bb701b40208aaf0ada1c2c2914d75956239b4058806b009e4e4c6ed4ab1816235d4558803300f239d2741c63b0ec21a5c34d807924052ac66ba8ddb06b62ac473ac5c71ebd376e2e48f749aeb3c941648a21057e3d247878ccf0e763b0c01485c90b8e3dd47af87650eee22ac2a08f5503c6166430e86e92159333628f936495ff0b047874a219e4a0b347b64105841a08240388104867f081c1048a21040e082419f4afb96ee09145b045559e6a15547974af9820601b417f4ab7955a290a558c07927112ab62e485c71ec12a7634b869b152301e43b693032405291678882d91edd290e34e86970d221a6c7528ead0b8a3a8a520cea9058e3a6a510ca21169a095c5b04a2184c609245bb4a099dca3bcc1638ee09187230c78c82df1e45230e16282cd1e69207616d8f1a8f8f00cc0048e610f8e3954038881d08f6121c461833500b6551a461ce611e7a207401987c71caa01c472f8e610586398c452c01700321d6c793481d9cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x160408b81150b323cc228fcb6d087e2daa0e4ce9b05863a720afc74106560a620a9c0330076054c28f8883009e1204018847b09d2082c1068559004a09ec0af81c88ab3013c240803108f613a431985588c6b18d4124825714c118d6527824b15e118ce1038209111513ce027820b041a01a4019803b110618cc0e4827b155e009427f84f30b3215f2319c069006600ec0a9851f009e1204018847b09d2057e0af8776856b29cc51e82631511057e10582070d2e1a4410682090af61bc419f86330e9e00943958a88809f057c15a899300d2082c104804f04f610a43b09393155e3bec3bd8c551dee3bac3a883f50a8215cc33b8eef037a471431f81c70c6a3aca4c9c2b502be264c01889a1009f013c77049a1944200f4105847b040e120434884850d3609ec0358761155e1dec217883b07d618ac0c3499380620ad4763804f1dc209ec0358761155e31542b981f90051057e0278ee100d600c477280331106057a027c0311dd20b0c15e804e92fb082c1068acd159e00924a5cecd05860af47678a211d91196678682bd1e45153e2a782d705963bf22a7cf0105823c6a15ac0311dd23bcc16b82dd009f3b7c5108ee480631a5c34d8209009e071c0fa81f3056a00c413d89a5155e19542a7865913520bfc20a8ec71dde3acc7758efb00c64dfa32cc27b155e07cc0fa820b040e08341048541011e147c012877b09fe0fd422986590ab2222e3958a7304be28f2395c24704a6293a32ccec71dde3acc0318eeb0c822682319c2070412546419f45998b664fda2a7c761042b115c3bd4031809e07cc34b869b0062085477c89a6842b0ad401884ff0a9e013c0fa848709021a4434d82090e5618cc3168599042a15c40659329082a4f5c2ad83731ede3c8c7608e8b1d520d1430e8109173108562a7820b0d2e1a4410682090de2196420a808f004a1d3c37582148e9f081c10489fb0cb7297c1238a868cb3155c2ad8f668c670ad402781f303ea1a5c348869b0e7e01042b686590a3e18bc29e85c5907a19522ccc5991e3913ce1048095082a010417f4031856a4ca434b848100620d5e41f887080630ad402781f303ea071c39584f30a82023c3198103006202d4441803280631a7434b86910d3600c47648e991e1a4b5c75a8efd027608bc320874f132500c634d86910c5a1a5c329897d06ae3c8c7668f1f1d6e1d3409d822f00610d5e10485c506ae0b042cc8ed70c3a08bc3208d3c8c67082c106857d26e6252a279c04f0e5607cc34b869b0ca60ad4105820d0412196c20a82ff02064dcc00085c50a9618ca15ac04f0412023403582b50e5613cc20a472b94121cac5108ede89e7013c046806700d601b415a800903ea1a4434d8af905fe252ca7084f30c5d196e1048ee11e463c7c2a88414856b229441f84810d2e21d2027c04f056a222c033806b00da01a47668ecf1d2a3b54163865a91170ad44bb803291070cac44142b5809e082c1048a2111160ad47648069037a06ec21089770c6e0fd478a8e7b14823c3452180811562158420a856d1e0650448fa4ab18d2e1a6c3284a438d2e1a6c04d85710ca10ad615a804f00ce01ac03680691d2a3b3476a82c10cb73b5c45285cb1db50ad60278a41056a0ce410586970d3608240dd8ed705823b344d294b70cb50ad61058209037a3b5c1608ecd27263b6c9a08ed5056a4de41ac8a42856b4e4c76d8ed515620ad45214ab19daa3b6c1068209055e03ec521c5cb1d29290641f8f3a91172884027820b04123b1c03481bd0376108420e8edf11161caa510c03f0169222e34b869b0cee0d8432846778d2e1a6c2b9865086834fec1a043618e6a0d82027c04f007a010434b86910de619dc0e982728cef026c7598eeb0d221a6c31680290ae218740e78ef1168a17e46334341a7962cca139c209040e1be49f740298d2e1a6c0c586530d2218b47778eeb00523aca027c04f01210856319808082a7082c1068272809f026c34b834112e619dc036806b02a6062c24384810d221a6c104894b114a15e41b9939b0ca61bc41d1804f064e08547438ea51ed63bc4084888a842b01b410a8487090201ac1b9806d040e082437c8a210b8e290a510c2091d463d84445c3451115252e4a5863312fa171c2e28f1e92fb3aa41608e9a92971a5c34e86910d3602044be92d68e573b841608ef28c673c841608f668683054c33b83410122019c035806d039218cc0c586970d36194c9cd804f05760002319c8a500da019c319434182a619dc3958097155e09ec1a0472b83161a5c34d806700d601b40e488a5107e196c000863305763c845568e9a8c673cc45568e9c839355140e443418af255240e4cd831e69054e33b8487090208243a084f3053602d414c83dd06561604019806700d60db40a983410c6646dc504872b03923ae2445d1b716ce06445cd463394823a722cdc7630f6d0d06348869b0af218bca704153865600cc033806d0902121c035836d0b020f7427982070d221a6c319859b111622941a08b5117322ce455b81529117166c01980670902121c035836d0b02082452091b70e5728249e381c9058e3ada2cdc03300ce01b42cd46778206062c34b86910d36026c04885410af615c4028806700d6194c9cd862d009e19dc3a080b505320cac3958f531d8200a47ae472b84ea1d3c1638e9d1cfe3cbc3958eb88cef) (q (ReplayFast.packedGroup 6 0x49472c805f1cae073c0b18e63067a10ac0fd82bd07f202d40a995410c5a187462041639cb2395c0e78e5f0d2e1204242869b107e195421a8e730806190c0fb8c4280bf00c40928e591cbe1a5c24084850d3608bc19e883f0caa10d473987570806190c02f897d114a21d202fc031107e39cc013804b1cca017c17f41258062397c0928163067a08be02480b482c700c41058209107e333c0f88e731cba1d5c0b183f5045e39949cd805f007200240de863705ff21044788e70845f082c103804b08a205fa0b1c6970d3608249a781bf00ee1942092c0310d2e1204092815306ae0cf20a9c04d016904960188e571cca017c0928841067a02d4004883b1cc6397c1058481090a08242168e73038a0fec3ab86370ea9049602f80311cae187401b84f51cbe09d439a8e710e5e516449e8943132e045441f8e730eae1f6c3fb87f111020f1c42a877905fe397208ac03108f6121419e83ed0642493a02fc0310a8215141b08e66809f001c018820b0412013c08a82810e8202d41908049008a54fc0048027009a0a5c1dd812502a655047358e571ce21c9c2ad805f0c3a250c4909369132e058c3fb8e590fb639cc21081bb038a071c9b6415382a63b047458f711ea6078c30e872f1332250c490954d02c9054e16685671cfa3adc7948f1d28fe078c30e8943124205941088ee0824b001c08a804f016a002434b8481134a3c1c43a4115809e00c40a981151cd6041472a833f024a39644d28e730c861a5c34d865504f6082c10682091cb608bc0e98c09150a07dc012845700964d84a5b854708290cfe027803102a604547358e5d0e520cfc0828e55024a396403c8e670fa61d3472d947d0676147a19fc031067e041472a433f8062049472c8207067e0c9c0e480e10086011c2d98e571cca39a42af81cf0dd2473a19fce530212396a08ac04f0062054c092854f022a0cfc03c8f5d00e2156219fc04f0062054c092854f022a3c3401681d700aa1a5c34d89a51ee6195419f8345113a022c2a0855313523d721a2d3d30a164d047ae433f809e00c40a981250a9e045410383450ae6041c0898e8b1ece0c9c2d980e0824b082c34b869b041201d4214955c822b0b640188153009e04540048f07148a049454e8f04824b172c1a28e98822b015416c803102a6013c08a81251d6a078c01584fd0ace09ec34e820b0d2e1a4434d820d13da009496b80710e9a15cc44989531146022c08381c91cf5049639f84fd0ace09ec34e820b0d2e1a4434d820d009627b401292d700ea1d3476481d70c82224c4a7936926de538429385ad0b09045616c856702a61a5c34d8a910412160c52e404f8062049408a804f067d045673181151cd50496018812505021d0405a832100920114013804d052e0eec4b883692a82398c72b8e531cd6079449d861d128624840b282111cb50da62cc80530cb23d1c7458f531d8215740f581070116228c4a383690b2a18cc3d2465980a6159c1708ebb1d023cfc0f1893b020e1fca319c47b090a20141f64125824a39ac72f82cb1cc5166675482e11d3d13ce19091eb0f490cf62798e5d1cbe0af473141c9840e08340e44153867a054c73545598ab229142e585739d520b6474c45598ece0d6ca45454f9dae0b64764453f86b609ca28fc0311cce172c737876729150bfe19087a0824b049417f44f389e60b541648efc89e73c6c15f8f00867f3d1c16c8f00809f0b84027433d867a3c8c15f8f0c867b0b3416c8efc85ff3d1c1668f1a84e7172c73741539cbe0b0472e412585c20b24791411585ae0b8472e404f9cd60b5478640318412013c092841500621dfc13d806b155e4d5417f403189021a5c08a8a2102a600c42a786590e6a0494a4b875318a904960a981151442013c018820b0d2e1a4410681250a9e19642bd86f1067e0af404086eb03d21d3c139808d011e4ca4012833d1d310cfe34886970de23c8437581e91e42082c106874f04e602340479329004a3a6c19ec11713fd04960a9804f0d2e1a4409284ff0ae227b4378808f03d209ca092c115272601ac0a98a21009e13cc19e83450d2e1a4419f81250af61bc2279c03108f612042764345841a08241ac80fa824b049416b8ea91eba172c7b741258d3a1a5c348869b024a4b5a19ec06b04f6082c103820d04124fec319808f0049054e08a804f0062054c104833d09e60d1420a44f39e8e01ac13d8aaf0ab63cfa1a2c06b04f62abc79f86970d220d1427f93410ae227b43788f43007a023c3758ebb2a5e4f0a1a2d3931e963d042798359068913ce03593931e96083410480fb068b172c74f433da7261cd43b0853f0eee3a7c2bd8573155a3d0a0a9c031041a08240a992e51d3d054e01881151442153c7a38f1b009e121c105820709020834073815300d20cf41938e81021213cc1b98f4b068a276c5a889d90422009401e8eba89e71cd434b8691292e15ec40b86f1102a0cfa19ec47b090213b41d44153809e00c4768822f090a120421580e7022a081c106815302123a0401d81c9864e036a0a9c115006228842a78f470e6a3c6c243848104122dac4e689d10542100c5b38f4d06e61d74a534115809e00c42438481041213cc0a9806700d60db40e48ed11e563a7c78d8115045e0cf45b341c982a600c4242848109e601ac21580670012013c23d84e912960724104822f0a3e) (ReplayFast.packedGroup 6 0x202c4784a4185e212a410380d914434bf4504c3d1066d27b605f89db8bbe16924d4c8791be5230e3c788c2934303b44c9499985ea07524cac84d108e1dd4206497192e237ca4c9c6d5046d25fe07392e892fb1ecc0ea497190f2375a4b1c0ef046d23ae02288ea929b03c41a6494b83321b5411a494782f218c249ec6b52a412486289874891e3144431842af8e3e20b4157842c905b208c416871e918702fc18648a992662422453c90b1269229605f952a913f126c96441b980ea06e220dc55b08351ea600587a882c709340b1483989a220e244ec25d2a69224e1359530911712aca4d488389625272209c497275d08160a28412827f081409f42ef84ee0bba440c49b0ea5165e25685968ab3127c2ac427380da09ca40ec7452a7d1fde2538a1a8fe71574a3f47f180d247123ecc6c326ed1f5626491708fa7081c4a64241841209021ebc4a5044d0d863a0836085ff0f5c17f41198e860462137c04d04dd1f1e25394fa8f8315e49dc477f80f226a23bcc4cb2756518c4384755899254923a9c6b32a791d4635988d52a791d3e36e86f28e531ab40ab849f04351bae36d94348d3b123c1c884e28cef1abca9044f38d6613ca092c4cf075e06ac22781248cb308dc8f881348c671b540c882348b970e544c145c98d161a4c2e3c80b299516660d584cf0855165e40288608ae7129c2b2c4c92941157e254938f07d5156635a821c8aab03b41c388d311b222e446f890b116e24dc118813309c61f0c1fc834e8a9f330405e8e128a8f17cc099453f904e211a28fc133116222cc46f89310d0608da285c79d273d13ce05e821c88e71ffc38f44698dae21c443684b70f56510411b440d904a5292205c4d704750da623784b906d2138a1fbc4b906f20ba4271847306d30fdc1a34361808a0cac14e43038e7a0c0a1a2c40d08d2102a19fc4d502010cf6021822127b2206217fc143139509ce2b880ca8233012c08c426d8af252ea117c069028207bc0e041cb9f1a0aec7c541c9a13e42c415f8f8e82c709141288b6082bf01bc0e24153831e3b1a08ac07127e9032600c93e8813f098c12b8be480a3092c5f7404f8d2e1204439403380662cec0ab8b52806705740ac8b3280631d943db4027800e009c02780311186054c02f803300f2013c01881530e82017c019800905320bf408a829b07be0f74461807100ea01442c0815f05be3b047458ed71d5200ac0e5809f1eba1d0423d86910b96171c7b78f670efa218c3cf85950b5a03242b288a729b5057e02780311186054c02f803300e21d04004829905fa045414d83df07ba01d4028858108f61a442aa8f2f1d3a3ae473f8ecf013e172c01581cb1e72022c3be889f114e218c2cb80c882a7054c79a82d91dfd054e16f82d11e1900c602780310f8e3984735805f05a6397208ac11505c20b7c795411591523cd2027c735009e09e402f803300323cec3ae94a7009e017c01887c71482045479c82db1e950456018804f00be1f1c5208033022a01e40af80710b96054a0afce911e5d054e74f82db1d3904ae228845d037d045608a881d1e31045616282c91e55017e022815e809f00c4027876100be398472e82cf1cc618ec01882cf1cc63964420883f1ce239cc0188c55022a1f5473441158a8215bc2ba8e671cca018c4b1803928d1017e018804f0ec21a7434b86910d36017c77f955f0c763b2402a8841107e3c4c78a81d718aa150408a856f0aea4b5c3ec8f02822b1f54040405f85aa0b4479584810d2e21cc3b0827b172a3c9a027d5471e32553c77f4027800e013c79d8027006220fc19e883b016a012408a402780be1a74348877f004e09b40a9812b09fe01e42b5856f13da3a0c7a582d51e2201142dd84f282a709b4013805f102620fc41d822f016a0c8400495508257009c1368f6100621dfc0e4869d020a1a4434b869b1d5a150402f81532a863c440b182d503ae04ac7a5426d8ec23c1c1ad801900ea1f04159416380a63a3c7be810704da51c20a9c7350ec21dfc2a081050d3a1a5c348869b016a0c84024815300120a5ca37877b08a23ab47b08f7d1d8a3d5c7a5805303d64dfa013c1630e6a1d843bf8541020a017c10586970902121434d820904e602d41908049008a054c0048027052e1dec27984510b2a4f3caa8856f1076194421781bd038e39dc17f8e9f1d5e3a8c7508e930ea218fc3aa42ff80a6041c2e5808b1d7a3d3c44f861d226d09ce3b0810500be0bfc41f827300f22654a5b42738d3a1a5c348869b04e50bfe34b84810f5621d20e4c207064e072407080470b6615fa0b1c761020a017c1fa94b70ef60acc004835b016a058c11782ff1d5e172c7b242ff80be1d841fa82b306b61dec00480b502c608bc34b869b296e041434e8691107e09ce13982d51d32172c96b42739d3e172c7a0422f9e223df416a883f1e95058e34b83f50ec20acc1ad8481102621d202fc03100be04143b08e5502c608bc1fa94b70ef6399c4528272845f00c40b1883f1ce6017c4208e710fb61a5c31d8e590d3619543bf8541020a08bc03c897f1ccd058e02f877f0062041472a86970d36058c72c8075085251bc737822f0ca215bc2e48e68845f39543b0934328de39bc2e58e6682c7017c3b08031020a39540b194b7056614fc7334163831612042428125905210ba02fc03109021a44242869b1cbe))) (q (ReplayFast.packedGroup 6 0xfba78ac4a909a634bc97c80cd01a61a2c1208efb00493c4e2f4918a9e2311f41f44f0f85ea1222213c4a9052220241f543ff8406237c48583ff07b506a60d484269e1b019c04a47d381b21f4a783c3f909c53c1629591ac9e07135c780c0e728993bf6254848907d20a3c9f84ef9852220241f74ef7a61e23922f1c5e313053bbe6a7893d19493b5e76b8d649343068ca5c48c382024232207c1ff23be07e21d9c87915e239f44b883b31ae20e543c5840f075e13444618dad13421ecc4148e8b085a212c3ba93e4934321e44b88e7d2866103a461c3af107238ac17488c311c224344c98d2701ca16640d587ab053e102c073834a88df130c11b440f95de2bc46fd89a109aa103c3da87b31d163bba207cdfb134213544378dfb134213541d98d710f160e5440980e51a4e13047438e2b0daa066411a88e111c6230c49382e708de103c14f83a906dd26861d98d710f160e546d683a505d212fc46188e1121a268477b90d11a4d3bde25f80ed04620d1c20183f924b926861d98d71072a1e2c6d682e9118624344d087ab10d621a41a680e701da4ba469349a1872a1e2c6d682e91186238407288271a4e268471548c3893a22e4481893d061a230c66480b11c4212ac0b887d287670ecc6938ef7075e134477c899d0d2e20a49c8842d06d603bc74b4ef9875e20e471586d509a236b41c480ed098608dc4728911105210b414f87b1069d3bde1d98d271bf6130477b84d51df21eac3da87b31dfa1b5c07785e9046e239444b85d50a522bbc578839b0cb201f478087751d161c7a780c8490a2611ca77ec7b315de2bc44ca4ef99dee13541d98ef910dd3bee10583b125f93be669380ef1bf6130436b823711c6249c2f4881309aa0e6c32c95090d2e1b7c97e8e2b0756066420782c908113bde6fd83b31a4e3ba46d64ef5868e3bce237840e9dd303b41c484c10f62207c472891105420d3a1d9c6e325de0eca4cac99508190ece77480e50f6a2bbc578820909ae4bf41d987b31ddf1c7c4cac80913293a7607c8e9c9dd70a3c0ba83ee9dd336b407883a71cc10a661d78207095605c444583e90e8a20dc14c9391008a3b024c9c0ed0986264a770d08f1d9645ea76ec90711b10fde4738911126a0fda76dc101199e423a76ccecf1a5d3b5e49e8cbc9dab0a3c9fc4ed181a60092767d2e9014a3332766d25910ae496a764c07527193b1637192ee9d874ba40558ccc92c734e436b89629d831a2c1154ebf91b202f43ec496392c634e275ec96319dd27b6358878f13d93aee0418fc09d731dec1b94eb794c210324bdc97b00e2513275ac70313352536174894c86530fb41f5832909113ace15092189d5f0e748c24ead8f362482755c2a11d5310fc90c4ea589520ebc2688ea389120bd43db4ea1a1a220a458a4487890611e4243832c98d717a409a4c0b98d6066460545138b06144c2c24e9f890611e41f54e9d81ee00922d6c5850b5a160a74dc23f261a070274ccc451c1a064468d4e9581de33ba749c3b30fd53a461b5944c9d1f0fac1f6804905312a965518aa50e3d3a363c58d7e9d170ecc3ff9396890b12a426a8e7f081a121413c83ea9d0f209ca334e8587620092741c43f15a53a063cd82910eea20244904e7f89524bf498b83b30e3d39f617189709cf70a848584b59903e130c5ac4e7786f60ba424e86b10f1e02fc46189091266276a1ffc34707fe08c23ecc93f13b51f4e363822a8f5305e4478416d8d8e12ac3ec87d3259a09043d4816d004939d61b78e6506e120de26a883710660cb2739d1b301020b048be4e71a116422416090929cdf4b348798228865b4c5c19684889cdb03bc68d4e6b897a12e468d4e69870a0e446a74e5589763952733c45d1ca5258e25e89629ccb01c43bd4e6384524b34021940c9cc336b41c0908d1b5a37ec7658e5f85420e048bc4e5d81de424272cd22310ae489a72bd08921260b641608f891442422a72ac4b91b45394e58a8d749bb733742798e429b07122498b82f50e3d35d60808d74956312a45584d75a11a333e07880ef19fd333611f92e900de03fa620c6d30ba50f4697184e286bb12a41e8835c972b011c2934b158dc6135c868823f25d2209c037947895ff006c0e042e390f20b8a548c5b30c0123e6033840a85c70e6c1718d7107521e2c8c787a5073617a447c8cc90176462c2d9903a91f312ac36382290b66462a171c45d18a2020c1cd84511bf60b8c47c83a71b5a0a84521cfb9144245e247cc787004e0e6c5778af109aa4bf41d983d30bd223e466488fd0f2a1e6c38f8a41881a1ed443748fd8bd2388430080bd23160c9c81f48f989aa12a447c86010b661b1c57f40a38b0e028c2be48f984460c9c8c542e388ba3144041839b08a237ec21b88fd074e36b41508a410f921e241718e2111f22a4445c8a43199129067f79223144301ac9bc48fd895211746288083073610dc26a82f10bd229046648b151486236445b88fd026e1f2405880071441290e24f86b50e52086c5218e2691fb22dc47e813705ca02c41408336948313545208b159c4218043c491b495ff12a4103822b07a64bf257cc2f10952009c982832e8a27144c3004acf81de1b5c11b4ab7a1a2166c0724ab186622abe1e88488955b1b8c26b8874953b05f41154a9189521b1c06c822b07ba0cca52ed391148b1ed438f4a43829a) (q (ReplayFast.packedGroup 6 0x4342729c7950e3d393e25487d301b20f741974e3589a64bf2518c44b14612c7604d8fb8953b063c2044a5d8d862a72158c9ab05624de403a865683730e7402d81b92746114452e84d51df621e404185e9163a1b8c868823f0482209c0e04b1d9cd6351c586c0ef0dae196252ec05b074e394a0dcc05b161a135477d81b9133a20a434b887083734e8c26a8b1d0372461452e887110de468436f835f06b606fc847917b224e100c7364c59807a0fa2586cb0d075e1344414943310e210b434b87671d492c3602d93a3161a2c7622088791c212c3602d8b151db529769d183f310f2449c708818f1a8d266e225843f188925ee041808718b1258e26a86e3048208fc97481c106be3a1a46ac35b085906e626a86e3048208fc97481c101ee3a1c41381b906be46548bc918507f6112c622488b8dc6135c4bd48758882384241ccf251c2120de37180e521a208fc97487ab1026062c07392f28fb312b49ab448f8922123c64a467f999e395a2aac49111a914ce23384e28a6306b40fc4485901605e41f744739df211cc1f742998fb2236202dc05b053212b4402845d0b2e218c34586c52a12155440284ad10c61b1434595090c02135443888270f661ed4350868d0b2e546c407845d1dd61e6433f848513362c745928b0d040212442f48609017a13cc2c586d31d1251b214cc05b08ba21e426a8533075e0a644148ce5085e12440d781ab1a8e12f456780ef072e238441b8531133914ce43c8533107217a46c688f31c961e94300878d236920e62998171095621e470884b916622cbc02d87d31e2a392c6a38acf01de162c2ef86d7073a239445b88970266174c05887ab04561a2ca84453390f2384425c805b09aa339424885331b1a0e4405d8837116623845678d470bd23c0241bcd8d01762cc4597845d1172240c79c84f30cee54847258e4f0d42202c2e486310c5e0fbc3a3860d05020c2c183878705ce25f42068a5c8a6721e467284911c2212e402d8b31165e11742f4839d0a3e351c56786d701de238432c88b900fa20dc0ff451f89aa3bec22e851f10123bac299451f89aa082407283638f6a1ecc73f405b88ba21e402d83af06c6201425683ff905250dc43143639b86134441c8829070a12ec728842f085a06ac14f8d4701da264c4728911069e1eaca19405b80b605c4a82805b02e212ac72a88791c22370c1c283631b1a123c17483f71e42351c07683ff1162240409987cb29d10fde05880bf04561b1c725436390f2370c1c28e1102e212ac72a845d0fa63be47258f211a8e03b41fb87870f3e1c343be83631016393c28f80b104561a2c439847d07d20c8479282b31d510d8e0b884ab2a2e0d8c1958ec087ef21e40b884ab0fa6392c6e183851e42351c07685f31c22395422e88751016393c1fb80b10266147c45888b70f76237c4858939069a08c41a784671e0d0fde255822b25ee1a2c1fb487596622cbc4458eeb09060ec497b83a71e4a033421f8025243201c485c43639c22222ca8b847d064221d44d5836287ef3be45988b2f1c22120c23f82f507d210341888875297a0d8e7928ea880b70d8c256880508ba165c43186c507ee0e9402d8555a92a213202dce6908ba2014256859710c61a2c362855502ea21cc8c8847d07d61ef402d918c8aab0fbc1f6874108fa38d43d143f786c6201425688630d8a1a84348868b0d1a165c22e8eeb0f321e4c1ce83f7029a155433f89631337298452f840d10da2114749875b0e3d258e248821b11a6237c4b1467f865603741f5801d003e11f420688708aab053407290d109ae51343b18821262e039c38f8a61161a124479a821a87ef165c3c98799100a12b4431868b07de0fb413c832108fa21c420689ab15662b4c7418eb286c7395443c8e1119ca370c24883851336363405d82e9074a0d8c0bc8f391c9e23642aa86af120e351c18684d7289a1f2c073898286c721e472a8ce51b86266c6c682e901760e1424882011c22117433f8d471dce03b41b183ff07ee239233fcdc3070a124433f499b90f2370c1c28ce50922384472a899b01623d1c41b85550cfe351a7a3cce508ba19fc6a380ed06c6239445b812f00fa07fa33fc0e521a21eac4138e5101e217a43698133116222cc4af88b90ba619fc10e499b9caa21e47088ce509222cc45978f4b106e234c46f894d01ca43447a3876313353d2e43c8dc3070a33942488b31165e117477c8f471a8e0d8c46f89351e9310fc2714f4781ca434420682f50efa4bda41bc14d02f2086c3578e4e86c703b4118818b03f10a661d7820709561334244899d02e2113c1f4888b0e8a2cc441b842d06c60a627a1c5e91e85391e2f98e469e872b3c0778ef68a3f17cc355851e87ff237c07683ff0d0a08da7a0c0ef0b953cfea4284f29e7b4c249ce4f3b89aa1ed41b7876b15593ce60a681790436085c35780bb1b093cde30085e92335235646a84f29e6b17cc798c0bd25a13c0678081328f5f0bb43d7834c9e5f17a40994f2b81de4082794ce5725a6422a4b1c101199e258c05e9020929b2b3c6a348a79b1a2534453869c9e4f1244279494d9b8625346c64f258542370a791c68d0ca53c8626b86e31db13c7e033806f03ed3c76404884c8a673a74a264165836214cc32b4161926a237c567400382ca000c0b04ebd99de1b5c75e4f1b8d1a1a642e04f198502) (ReplayFast.packedGroup 6 0xa3447789970c361fe2630c977131700ec74148fd8b2e01c2177cdad01e23982062c0c523a252d47f640c59cba0b3416c91b8814301c43b580c5131623f41778071100a028479b43298922376c10d84f302ae318218cc6c9264e0c9c43342ef8632266c1774319900a0bc425483af099a0fac194832127590bbe628831905dd23f647e80c49463130432c431989520c6247ec071100a02843b5950700b633241ba84a911fa21824c5c0c50ed60e9a461c6af0922055c10d4427858245ea18bc31f07d1031603884a9018a0c5c18cc99d0d22009c3c3880510cd0c5e0628317084e230c3b5831918a23d8c6fd48c385e2262c033806b06d9109e3b5805b00e2109c0508e21073617cc416c6012315109e40280708633266c757431789aa03163b5807109523a4446180c5230a3b9402d8a311d524c5c1d7880509123c3c21383eb07da0c64416828f062e4eb42179327277d0c66254848906320faa463d0d101ca1b8c3b18f3c91871dac748807108fa12048c28ea91186203440784a9100a165ca8d83eb07da1e4c13c828f03024efc0118015105a2114463843091871dac74891851d52133c02d8dad1a4e03b44614ea99d52016c4cd4ea99d2236b46fd8f291cbd31666fd8c5918a13a461cb83811b591dae22d876a9cbb3f141608fd49c9f149c4de8047065d2ac6083903c901b12a4406879910c11dae2788071095213b423e876a910f0a84770476b895220142cb832107d5086605e821883731a5406680ae80e301c426a81b88a93127c279451f85b60b7c1629230837306e403884cb1b5a135c69384d11dd10bbe2218dfa841b0c848c04105893e4b7a07bc2ef110d01c678081b90776041475480f70a3e083473e854908a201c46fd45499c3217dc1b58603289a39746934071886e0a7c178837101ca3a1c0388d271c56130407386d5033208dc4718927080a0eac99492fc841b147c07b81b91d522bbc57881050a920ab410645499d5206e4780810501ee15246938af11bf613043b587ab06d603bc36b85e9159e238447288b9112e174c2c58e2125b2332424f92df1d2e053477c83628ed7041407b851f05e221bc3b58e748a933a44072451f83723aa408280f706b63c041dd851f1a4e3db47438e2b0a92267434b8829272115266fd84c106ea1b540cc8f71046903de0dc8ea915e204141788f0101ee3dcc990836d0f56039c2a48d2705c63d842288e190c0637ec2fb86d709822b3c47288970ba6162c7108e4f1ed63bc41b14549820a0bc47b9836d264203dc0dc8ea915de2bc478084a9041203e42f48f3b05c60d8c77d8ab126ca386430182910e6a1cfc74e832f00761dc42a44f7381ee3aa478081b907760dd428f8d271eda11446fd8f6f89823b6e7b88ace81ef06e47548af1020a0bc47808f6f26420db43d580e701ee349c7b0806f0dae17a42748dfb09822b3c47088e51172225c2e9858b1c424b646648f6b0ab20d8c058858081ef04141788f6f06da4c840dc8ea915de2bc4254820901f203dc1b18efb05223a74198832f00861cf476d4f6f9d5206e47b78f351bf53dbe75481b90a3e349c1ba8f01077613047b74f7191ca22dc635451f820a08244ce810503723aa428f4f6f959e239445b8f6d18d703bc6354f6d810e020c70c83b318a1147e77d8aef15e2147c4b1498b895225dc4c5412f81de04ba754c45b1d513dae004801309520a44198832f0f3603727b0c2f1095203f499493f5003e0cbc14883629317262c0484ea9902a0412274c3af085504160dc810509d2116c7b584e91ec211447544f6b9b5a0e0469380ed09523984772908d075e113c2448c5127824c727b0c1b91ec236b4274810508a2397c6fd48f980d223e24dcc9b910b53da67f888571fdd3d8622d84e89eb308fc03792e882f712a40bd80d304453d4e0488977007a088a7a7c04306653b6e25483ef07da0a3c7424c598542110c90c44e983720414062cedb095213a46d68af1070246147728f29075e1224062842f0ed64e340389523211a03b469340c5a30a3ca41d78075271a1d848c682d705c245a47dc828f018a3162794c29f0566290c3b082e123193b6e25484e91b5a12a42748af10702397c8c28ee522f237ec16483af08563ee40348c59034a3b6a082cf591e9e06e422d84511b5a0a7c9bc8ecb00ea08ec69380ed020a0d747944f4f9eb211447ac81b908b636b46fd82a108ba31440418fb71e9e349c7b080ed21153d3e7a790af00d2002c0068f5303813d9e04182a11f6d3d963b5807127193d8e04184431f753d860338091001603ea097c559259e04ba7afcf5f05aa0b248b34f5f9f6e0af47da4f5d9eba0b2c1648fbe9ebb45fc1708fb69eb7215c80048cf893e233c96f4f59874e12a427643d587aa12227abc92311a53d56a4594049ea71b846664f518e66473a7a7c23b1e9b019c9a94c59895201a462c80909e970b5c8b34c59851e31627a3c2a108863f5a082c1051d2d3ce6868882911153ba67748dfa9e6b0ebc414842c9e4b1eac4394f158c2654e2783c06903813c060dc8e2f08b606e471784a914353bf6a2d8406841b267477d820d004e1604012878701ae1efa76dc4a909123bf40ba93f09da352f44d5886e884701ac2114eb380d61dea754d3791d9601d411d4ea5819a3b42741c01301b906e626c81b886c713541b14e579052)))) (q (q (ReplayFast.packedGroup 6 0x24481e803d11de12ac1fb412590f247142d881e105de134ca2880e7232204940388f7d075e06dc1d983a90ced16c60f082ef09a601c48c88f7d0dc608fc1c89192889b0d7c07243b3999217a4983439185de078426983bb2a4a016c1d98e2b1c32180c8ff85e91e0907860f0844d1c5e016c6a384bd00e236341c8894d11ca22dc7788c6a82c30584271444d85de1284263844d03c2351c0388e11232211647788d2b1edd07862d88f2503c2113c1718b1c83c344bc79282ef0b6201c47be84cd075e0ea48c288291e6a10bc15681e08cef3b94177807109563d4ca4186771f7231448c741e1a7460ce40de941b001a438404881e11f7144be79280711efa0eec02d83b31c3217dc30183a923153c9617785b1099a1284226c44d09d931463c58ee88b6331442d882e3225e2c760388f7d07760ea47928b1ca25f11742d84c5188b616c68c885b10d3b21e46fd45b1a322473c34e84ab238a01c48c88f7d235a0bbc26a9501037e3ce4470893110f231440c78f6b0bd227b43c580b12256388489785b104511a768e29191235a1a748e7c8791a4d47168c88071237f21e46b8469d89823ce447088df117224d449e8bf91992110434e51ada32201c41dd805b076635c46fd8d271c323df43c585f7235a332447987a50c0a46d28d6c0bb1ed5464e4cd83a92309266e4cd8dfb088631428c8c2ef226f1284a3046779eea19da879c2f7019e164280ec4b909c53dfe06f822a9efb0e5c1c68d709a87064c0c78d428cfb22c44c1895f0cf93de628893469a570e346c641b7836e34aa7bbc6030a5649aa7bac73d0f413dcea5f84049ee303f4a9b4f6d875e20243ff82ae9ed703bc2f48ef71e713d8e38687a09e7313045674a43808601141f7434786e20db418dc7670ef50bbe1a3845100e20c6c1778a43074a3ce4993903b1df6376e36287d894870bbc25680710743132c1d184ee85df376c03883a100e2376c177834706360eec5214f618d7e4dc279dcfbf1f6e0b047da4f399bb601c41d08071063635d43718f2989ae3b3a73ec00901fd290e7928fb91486026c73e88389e4b3bc473e897a9e33038477d903a9e031b144314efb92c6325405e8d7e85f7002c04840ab81560bea778c08318dd3bbe4bb803b0026036a774c083183139560418c4485df01c402d83a105dd376e22d834699ef1b2410394d7118e1df40724c598d8a4e7c3c888c692c702eca09409391f2024a43ac6110d3d0d1e1a38ee100e2258c6ed83a51aea395c62c8cf712c6016c0388ddb074a35d407287ab10e933de43c8c58914f134467b48759caa31bc43a88a687db0fa43a283ec98b301c44b18ddb068e38bc6b883a50f163ba477783a51b5a3ce472b8c589ddf23cc3d2918e9dd3258c0388d711b5a0ba46ed8d2701da399a734c49d061a509c42d4ddb9cd2376c6d64ee1900a546a747c2e91ccd36f6358878910b519de1f587411d1d178e05f878f06150d1e03885e3068e12b433b8dbd194a32541bd88630d8a038466b80bf1d51376e1c2837b1ae119de33b8dbd068e12b42f18071101e218443187870d8a03846ed8d711afe39a405e8ea9874a40ea6dec071068e12b426583a309d536e607090428cef01c46a780bb068e12b42f1880f10c2218c6de87870d421b1433b82991b71376e24d80bb06f60ba46ed89b99dba0c321a3c34719ca393c480c87919910d1e2f18071040226e426c805b092239a477084bb1dde36344778c6f05d2240448583a51dce46141ed84410756384477484751d520d1a777c87913713b8643c8dc2937301c472789b89203126c4698901042e3b841834ee989360fac1f68281029a2be410b4ee1829a3c62727c4a1143526e67178dad1c9e35c22f1c80512c6178c664887919c9178e40289630fda01c42f183a513720e248c28ea9211a3abc05d903b2842010c01d90e11f7207849d14eaf9ae221e46c64ea981ce03b4a288d271d2321e46a345e380e20eec02d8e2f1b5a35c435a837b0766386407885e29d0717dc09b4e4f81760ba41c48e4e9ccf1ec45ac4e618986237c4858237069a1b2c7924e5d8bbe260a6edc49b0cee376a1a3cf35053e0d1a727c93d11b2241c4bc4af99dba0c1a520c2d7244126e66e18ca51a9e3bbc35a849f0f1623744dc496380e20e8c27848fd9f1e42e416a909e91df363405d8ce48ed73f5c7e182d71fbd1cc667780bb19050f4e05d832b91b2241c185431b87020e346a743198dc64c22146c5df0141086646c88b7014303c409940718ed6028414688fd0f0e0e9c013807107a6135497e407180e21dac14680a1063223f41d38787004e0c8440287930f3212a41f8827f08fa08645308a411cfd086603880a10ed60a3418c88fd0f3a0c9c190845d100a12a41f883b106ea0864248832b126e22e4407831a865701c43b5828d01420c6447e83a70f0e1e741938027133a0dd421b845d100a086427189631cd508666288cc91c42020c2f986b3017a04dc7c1832b207e22cc04d85770c6222e40a68218863312a4a8283e106310cae6288cc91c4e388404181570be602f410c8329a59e04da18dc49106521abc6ed428d86360284038832b073620148c9879d0f321e1c42a84a90776135457c880f05190cae18d82f1014201c4254833107be218218dc76b1d2202842288e66851b0bf418d832b1c9e45a48c387310072) (q (ReplayFast.packedGroup 6 0xe6c02d84cb042e13b4278892508ee0e8c1a7c43b07a650cc41488d4842f117c097c12f09b24e8402d88792746363447782e51be504be0978e2f274233246b8805b2886375a097c2170df2016c1cd834f1aba37cc6598d0d186e02ec041812e869f1be41a78d8d11de0b94637434f8df20e6c265888901060d3c3988c9519de3bec9678c6a8e630e6ca218c8308aa3dbc1e9434f8df22224041844900b63eec777903d0e6254044928c951b1206441a749258f160a0c8cf8d0522d5085e26590d101ca1b8ca288f59047e085ca319467072a031c492824125be128427884212a0220fc0e0800d052a02440624925a8ce132c371823f03165144073945b0746249427784a128d124961ca849d109e03943d590d110260ba472b9459075a12fc890834d0402243c5fc892726ed085e26586e3047e3d64a2880e521a2016c063821725be13c42109501107e07049e8800d0529085ea2880e5018e0e6c02d84cb0dc608fc8688813074613c48bc8437084220e410b83d31cbe365a444cbf92886306210bc39b042e213c1e983ad194a12fc15084071e2e249445c88891df63252652cca52886353aa3fd31d1d191abe24b86aea8fb276ca0c85d2a5d716cc04046af8d5e4baaa3ccc95048e33baa39c3a3000951c6360862a844b1b1c0b78224a8df51bc12f8253190551be66482471a4d0c5e0b883171a5d32f665e82471a3551b66868247196533fe686824d186d309e67f824d184d311668d824d188951a661b82591965519e60c82591929518e637825919c9516e6528259184d516665e825918891f4e25787d2910f03b421d8886a8870e6c1418c5085cb0a0c1cd808308920b92a1ac0911f5d0ca605e832909e5509e441800499bb03b432c4c6799ba319c5fc4cdd82aa3372a0dd35d0ba52416a7b84ec91f725046828860916b247417389070611226641781bc85cb22d41858905121223ec44c82e50f9e54aa45ac7c90f960b9445a952a842f016c6728d8d1c5e23bc7088283075a10ec10b845f207a50c48b54217892e085aa09c3270455504624683cc844b03541125405864e0e929fbcfed0aa23fa29f7c507251117b62f68136953b238c4938a9c91130ba424a8888800b12940024a9d875a10f454e53e98932216a746d5052a6606121dec90311120ef41844e4b9d1a392c3c68d8c9d1b1e247464f138c023c4a9d6c05b27594f96246849119653cfe79f8ace9da712c476953d9891a39ac6a393b9159e4f3e21c83d09ee3007400b8f70a7974c5c2588b2ea78f2cc49a893c3896212229e0c29b06654dfe35f85c126fe16fa9dfd1f11b854ee634e8e10a75f0cbc3be87410f3d4eb65678d0ca73717a43009090a723007400b80fa906f138c49a89231216135c41b48c789ae082498b88c710c94e3e4e593898036005407f537f8a22180a9bbc43d0811231e3c988c6a6e7128c9e2531b897e4c6a9b8c49702aa2c74209536f873a138a995c4971e0a4cac4ac536d8fd218441dc5365876e10b21e5c3ad07954d866a3894b1ca14d56316862f100e148a9a9ccb30ab237ca856c61b006a42b29a8c71b00460ee29a7c01b001a03729a0c43d0791151e1c48546a6431eac2e94cdd82b23372285c4b10a15086624880bd09e617cc10c531d8d824d42987c4c92961174e2c585df0ba54c3601d80dc885f0ed42175307a5a61032982c05b1ed63432969c6c525a54bce300903ea5cb03bc69352df81ca0d7ca28415182a204fa96bc4a710c54b4e3cb880110bd150e362939f10c61e443cb8542a59311dc2174edd9006217a40cc04328e62062633c15502ba319a3a9d4e91dba1d4a904c4bd1e85481626288292409480e14f80e706d91fe63f387f8a3eb0d7c1d2460d8c1e18341dc51f190f236b2448c20909ae1b8ca2880e52a0208fc7ac81c1028a1224055c3650155056e0a8815b112146b63a091aca3d70cc402291df8e760a6a8e7c0ef0bd204cc45888b311be240c567846b060d22d647d88b4a38b20a4a19836b085931463c58c50a35b00fc14d434f81060554467434b869e11ac1a5476790521d9ca195193999e040485c4767885a10bc3b381af271925660ae8958a323201c3fe836ea25f49643e492569df71ad477d4f25900e2132782c4970d5e057410d4efb882624f460c4ef1807a05fa4a5c4c112953b96423884d0a363b5e4128776842f31bc0aa8b1d042d34ae0a283b898a302ec195893c87a7016c6e58cbd1aca3b5c3c5828307a510060268400963b235c48d83c8948b1cd4426494d83321b5420494bf04691fe600683b88feb246c47146fd8dfa372c2228dfa8dfb10ec21f8dd68cfb003400a80908cef201c38f4427866a0cc4022819a87ef007400780dc80e3109c8ce405b80b60fdc99380710fb21b1477d85b18c0217a481f444d9a4e3dac6fd43f780b63b8402d80711bb603821d9c4c7072312b468943718ff21bf43fa436f8f662912177cfeb0f9e3fb2171c009030107860778a88822b0dc408a836e836f004c00480de824b007c00880da80b70bbc03881e1041204945978b311b1a0e542f481b71c5e039402d86e328a21eac1af80e7231618040b688ef19ca19f40994125824a0bbc0f084d30dc608fc0db82e307222c72120d45109a6113427741b788b6049617781e10dc6090409291911c5e016c63780711b1a3bc42258fbb12ee) (ReplayFast.packedGroup 6 0x2434a86970772061c1a88313064a4dfc30085e90b623ef408390908623209441084d505e2016c1ac835f2a121a5434b86ff11ea19fc9d88ead06220c943c2840d0192007407e4311904a208441484d505e24c5c188840d064e25f233fc6030cfd23d6412882110524c440338ead27ea03f4188801d003e0c943c2840c8dff180433fc5e91ce50aae01483a709aa0cec1ba805b024a19fc868886f06b60d7c3d987b500021bf479b908f0a16123c02ec87925c90006438868b0d264344a80805b07ea10b4218827f08ee0edc02e82ab0a16219479b86010bd20c8400082bd22f9017602e831f0dfe3d7439d871f11df004414d46ffa11e2ac47dd405d9ebe0172155c0690fe2212c423904b0e6e18b4408405da34245ec847916b0eae017415f82c105563eec8ce88f5134e24bc8cc863f0dfd19fe01483a709aa54041ba805b024a204c41486fd25be3cdc28585bba772123c43c8dd71c562354693448f80b637cc9ec8e2e86234c5c244833726a21e6c7294189a7721134982887927b100a61ba812509960e7ca80848f0312115422f8ed1037e19fc1908311005221c43658ccf020241e484a908b2136100c68d8da31caa1f2c2618658805309e422a84cb2a02117c0df84370946016c4098821104a20fc2dd80290e3e0a6c0068ccf02020ee474b8f0e8053128c2658ed100b60a4c3a380290202333c8459093059a3e22014c67d01220ee40bf806d091200a4763467f891e062422a84cb2a02117c0df8125073e3b4433f8ccf020241e4845909b0806190c706467f824a0e7c0c48455091e20fc080867e8f2f1e6440088608b772a245618ab315a62c9426188ee891f04941cf8e570312117c58a4189824a04be2518a1a824b0624092946f091e514407293a10dc64bbc09684d7047e43447be812f0b7620fc0f9845d018a50c414b879725a618022ddc189024a51bc24793a10dc64bbc26b80e51efa04bc2dd8933095a165c1e9877d26b524ce37e8d05249e44ba2ddd46f28a203949d086e325de04b426b823f126616ec25688050b2e0fbc1e981ef292a03122ddc5bb0dfa240e14191c88f2f4f34177469d9d3a166a2ddccb304be375a247d2df074904960c48f7d025e016c1d481250b763c64969829722d2016c37e8f7d0d3a35c475e848f1cd60f422ddc18900b6049437e83a91efa04bc86880e50ec616e402d8f19230a4b4c41f829727a116e626b8e6528990496092818907523df472b8f1900b604bc96988a708ae0a5c365916906060a0c6598dd71a1a02ec90443039efa35c467785e91d2a3ba425e8658824b062472b8f7d075246140978f190d8a016c9698829114e50cc14b869522d235d416a82d7057a1ed47dc918d22f21ddc2bc857b0b7216ec42381250ff60c0a1e9c209262e31620c4c12f09960f4c0c494ed0df10626265812f094e0624277469d8506240a0c4c69d07360f4c265812f031233bc6b28f6f29da3ba20c4c3a30d3a016c09784a711f60e6c1e984cb12060a0c76f93170f2e21bc43883550f6a1ecc3458489291a218c9a887e303111e5e09784a70996016c47d83d307361a7448182831dbe4c5c4a6903712c602ec9cf87910f2e3ada4a6c12f094e132c02d88fb1dbe4c5c09280e1273e24263c893069207016c6598dcb01764c12480c4c1087623be1d6894c8d3b132c09784a709de11541d1805b025e129c47d83d3099620a49c18871286e1ed41ad87b306be1a5ca468863085a4c5c39e87e3154a0dbc5448a61024a2b0c05d828301de408a1e9c4cb025e129c39884ee842f0514185412f842e3df41d4890328de016c0978d8d11de37cc81d828307a504be10b91bf042e0ea47be890328de240409789090d3a02ec628828326092426a37805b08ae46144848cc9088a32ca484c05b127a314446c828305aa22dc6358d0c9207085c5fc8979025e085c86880e512121174097821721a203945fc89090dc6135c7ac92ef2a4a24cc3b183a91efa240c3d993431202097c5788aef1c5617a44ca8f771c312fe607290d1042e04bc02d890989ae1b8c104945125de08fc05581a3121125e6672825f1c5d24ce6b8825f192924965788aef1d39240e3c5849d28de0394a2880e70f563df4480825f017637ec4818dac921312d4a05430b8fce0ee210bc12f0996085c965830b124a51b2481c2e9097e53c2185c4cb025e085c1858ce51b1a23bc1ca82471a8e434407286e328a2204c3d592ef047e039c708818b069e370c340d2df17e10d3e1d6849704020ba425f834d2242243448786811172240c493821f060e0f04204430b842e04bc185834f28f10c2e1cd84cb025e085c96589250f160a0c22f950109e213b41d184770616320c67080ef121221bc1ad835f085a32f421d90a11a0a431a484c6d5102620a465e83ad087613040cc94c08617126412386b501760c2c484890725aa24cc4da821f0d5e27b442d814d1a7e34e43f688f11dca18c2492c12f069f1cc45f84217825e016c1cd82171aba37cc659893d0176234c46c88df120e117c4bc84f108d61cc49d642178736016c10b8ce51b1a23bc24b8283069e40ec1e9d43122d10d3e6c68731239e351a10bc12f08be04bc10b8bf1099613b423b873107463a54677839b2a0236241a783a30e620e6c84788ab238a21bc1e9881311ab0eb4444c4c112991cc696f83a2842f))) (q (ReplayFast.packedGroup 6 0x624492494d8c0617a485d492f904a208426a8ee1125d24ce1298e90925f081c25986c92a36200498b8543065a0c2c17f801b001a3dfa492d51b10061b242598e8d0036008c2a18e6e921f049424448f5895e1b24a0994d691df040466781da90732a241298af083b74b649cd41459a86302a02ec00b0dc61fe402e80050cfe135c11f9451040e05140ed84ab02e234bc22e9317014a06a401d81fe83b7002c86880e509ae514437187ab0ff20174002839b0cfe051411f81a3024a076c2578e570316039c40988390f661f9c112869d124a224643c8b2e90734ee41cd87e3277e0d2c48789270dfa0d123f1d3b910720a848f841db840e4c5c24487830fc602aa0a2c4d72a02395c00586e30ff20174002839b047e3d641038425062205140a081db0956224424492fd1d85076e4cd84611fca461488281db27451fe626b820709664c5c67b47e78f4a392c30085e924ed017602e82aa8fc71a74398c0d302de088a212c4d71cae54040e0435d895e081c0a281410626088a191d38906150a4e3c18336842f38ac43c8e50824b109410b405da1a203943b184d70dc6002c10384a5282a51447ac92df00521cc41ae8f5480534344252941509ae1b8c11f84211eb251440728207042e12240558313044654049bd400b824a00a402e93a128de0c8c1a887e307361b8c97780e528a204b4868876309ae08fc7ac88210fce002c666829306dd1f9e0d1876303523a7434e93f1014a522c38292f727810a4e14987e7018a20fc3ba8c551e9e07fa3f3c293086a00ec199873d14891f8e02e8029055651ba1a8ca5f04be2bba191ca6104be2bc202ec029024a132c25184ed293213bc1ba805c863b0a841a5944f068906763f7815d1f51017621b845508be116ca34945928b61be41d684bf05424344072945110261eac0738efc80530e6c014812500ba06262858f1280bb0e6c014831d00ba13546ba405d86a20e6c014831d024a54040ce8189232a21bc6ba82f10f6a0c8c9dc848f00ba45e41b68403224a107603793dd038901761cd80c700ba4232191c39b1aea016c22b93a301063ee4191836d05f7019c17d80fc864710741569125268602448c4803d0c8e43846f7815519c106260ce839b00b620a4412883f08c246340e383230dfe06248bc82cd1f7207d401f90e10536106c3a3918683130e6c06382b7211a3ee408381888dff46349e89169056e0b647dc43239aea0bc473a419d8736016c8c286fd105250cc789819d064645a439d829b0016002406b803f01fa16e681d8fb9020e4232191c39b00b60af48bc80c7211a4b9422289a8833b4614422918d05c20b5c7dc819d22d10c7607290d10ec6135c1048351073600a402d81251cae1bf42dc832310aa12c43cb93cb063a4614289c83f27a10c8e1a880e521a21d8c72b85b900b61bf426b95010dc60e6c014918528a220fc23093d104f210d437f87b301f24d0c19187e32762144c20647e39c7e21e470c46ff8b361c1414d85b1801639f221ac1f3047d0d460149477024904567b882f110aa0cc419787870f321e4c08a80270f6a12249e3871f0fce1f8c438868b10c50c7618e88ef08190c8e04393f686430e6c7688ccf0202072218ec7051e1e1fe414d43118cfa3c1a07dc03f01210326064801f01f50aae96f83a683c343fc88982c121dd00a61ba805b024a00a41d382f109aa5404155843725be0c44438886f0d161a5c1af87b30f6a07841a8831d0642122443293b9126609e43f1832286a3078401483a709aa0c44437835f06b621c434582ab25be54041ba812506a210d42588862886b00a41d382ab25be0c4426a886f06b6016c0f0846106ea54041af8437277216c4845909b2112100c15f907903e63e221a8c43700b6049442086ff1ce2142c47a41e180520e9c26a831110de1ed43d9835b10e21a5c34582ab25be540409282f108ae0d440f0831d0642122443283b70646210c39d894c864725bc3a28f2c83c300a41d384d5062221bc1ad88710d160aac09281e10962142c43188410dfd078601483a709aa540415592df062221bc1ad845706a21ed43d9835f064607841db939686a309fc0108017037a10d20f0c95b024a07843ba894c864700a41d382ab25be115c4ad84d5062221bc3da87b306be0d6c43886970d2a1a2c3499501024a0bc442086ff06460edc1898489064a16fc2e08577125e3cea191c8410dfe0e9c178837500b60d44192832326fe17043a1881086a3122498b835092b7026c4bd86030bd23ef24a6c71f0cff2cc443c8af083c31bfc33f8e711d5a078438f435180b6210437f867f1ce24b941a883370f361c7c408801112b63de21a8c7ed075610dc02d80b101ae256c7bc88110e86028c2ec8351116604dc497c08327450d4645c891926a6319ca08431180520e9c15592df024a0bc402d8829104220f441f83110962142c430892f0c0217a419083511ce50c46155883d104220a401483a725be10dc26a9501024a0bc41ba805b06220c74190892f277224ce49985b18b624b92499d0952132215c247492f89aa0d7ca84869709124f7c1dc4311855620fc41e882900520e9c96f843709aa54041ba805b024a0c441a88e7111eb4b9473685b1a7ca39ac271893511be21e49b0435180b600a4155882908c2209441083a709aa04941ad87ad056e2694a8481f7002a) (q (ReplayFast.packedGroup 6 0x4e845ab825d167d1bfe37f921924420b847ea46ff8dfe3fb41658fe48dff0b3416492568dfb5464a8e826304ae2d32365c2bd22d1123e05e8c8c883b123c20e467f91be4eda33bc4ab040e4c5c7428488883b10746a5838d1725123e1cb848e880f12fc20345bb8dca50042dd825104d22db22ddcb3504ae2cfa247c37f07162dea239cfe503c64412226c01315fd109e3c7849d117910761c0837717010f4e782948512950ed600a8009030d0176261820300b90d7636a819904710d0e3fe8676867f135c1e9432b8d823b72190c0c30f1a0cac440431f88ea21c218bc0c30f1a1d4a181d16b249e4672121c209121e090a10bd51b27da535a0edc73d0f450626141838f21d9031e34894fd004d00a6014800480bb237c49183db04620d0c202400b80ba0514063805b280211740c480c700ba051402d9401001623cc30085e92a0e0e6c0ed925509be085c9729501067e42ea0edc0c700ba051402d9401001612ac97c868b02e234bc41c83a707520c5c18f950904fe1ecc3da84728313031c00584ab00ba051402d9401022b4be434588a6818f05141cd805d0016000426884d5074e1bf48c98101199e118406394d72a0a26940fa8f8e818f017400084d5199e04040a2839b074e13449df8115018e52f43d890c0822b0e9c1cd8d74818f002c000847500ba0514a0082270b7613541d384d108fe031c96c8303084e1cf4a88879e818f01740a285bb000213541d384d108ea0e6c00586ff154a0a0c3f191b8800305141cd805d0016031c257800128024b640c486fd03b617a43009501042e1e5ca99829b022a0c8210bd3b91266085c69392e5033242ec20e914686070e6c49987e31c5e389c3f7922683b7051402e80010312031c00584af040e0e9c44182f1153a1224a8092d90c0217a42579401044e16ec9dc82171266349c97289a90332272c1ae908283130c0c02e8145000220e4a00800b040e031c25793171052115ca1b8189259a059c0ed4303818e002c00084af00ba0514a008839040e4c5c1d382f109120ed40edc4af1052115ca1b82ad1d4a08a2000c39b0002002c18180c6800301740a280010016031c2578207074e2a741788489089a05141cd805d0016123c43c92e503b51136a8d82ff11e9000600580c707360004181d2d91e250626a1988290016031c257839b00ba04046678767129a212c2418773108e522c21340018016031c4418145074e50cc3da87b3114e1a4c41494370016081c06384af05e212241db83b5262e000422b895b04524b3433f80d3030a1c7c40385170c5500060a283a728661ed43d9835b00ba22ac41480c7067600020afc4bd02c1031e0a2839b00ba002c1d4830308ee11e4259818928024ffc41c85bb0dfe0a0c06393b92a021bf410b87e7044a0a548e483211ee2113443791d90f6a1b2c1b691b927be100c0af91328d9752dc3d691cd0c8e44ca226c595104a20fc410883d1cea47441b791d70f921dc43e791d301021cfc2d991cb215a411a063c8292866115c365842d11de031c84f418980160c0c259814507520e6c02e81890dfa240c3f382251d5e123c14a887922d20d961418dd683130d94005805d028a0e6c1d483030966115c6ba93a31ee2020c0c48fb920a245a21b2c05d028a0e6c1d4830308ee20a4a1986cb085a23bc063908c860705141cd800b06062a941d4805d0b761bfc141844d0dfa4724a0083211072081ca80886910e221bc34592cd03ea07c47e29133021e4eec84f821706ca546a434c14507360ea4005892f107e1f9c8e886c70f921f3c11492eb23a51bfe6b8825319dd16ee6eb82531a190c860a2839b00ba002c0808ccf0642464c76890b103ea54143f1444d80ba0514181800b280220e4103931700162a940a283a9073601744148457286e23bc11492cd0086059c22682ad27ea00940678994855b06bc1568430889b0e6c02e8101232623f4425909f129a0af43b9808d271a42c2181c05d028a0e6c1d483030dfa240c6ba800b040e4c5ca8088690dfe1ed42dd88710d163c4c11492cd232a02c40f8844d224a21e4321848f164a150a2ddc7b50f66051437e85ba8dff21a40a2839b0752002c437883f154a1bfa434c14507360ea418186fd230916ee0a2839b00ba002c409886912fa16ea481c46123090c0e181814507520e6c02e800b105250cc22b94370d9623bc6ba8229211a4fd41b581af086123be972896f1d2a111448146cb9282493c42243038016081c98b814507520e6c5529169031305141cd805d075235d445394330d961ed41818189050625c20a2c00b094a132c68984cb0016129427789631512132c00584a500ba081c54e8145073e4b644778ccf1da217a430090b508be31141508c26828b002c103805d094a132c5448a9d12c62a9422f9501037e05145228cff28120a0c83d8109021e045c8198fad0102026c87185b30af644ec3e49138948b41e45229122954b50c49578222953b0404455835327be502c4374a8988aa258a530d445079129164b782831d2927ae39a873d108925f6103897c93534b947178e270fde43321b2d3df06ca27aa4d2cccf1aea4c9c0948a912175266e0b9822a828b051474c49958bd2180485d497d8d923cf24bdc4c1153925e639a932492df03bc6864963801624962528a1a81934e44064871e83130174a00800b1dc2) (ReplayFast.packedGroup 6 0x1c14385870910fa20a4444869d1bbe43e46ee469d887e209c414859707de253471f8e3d0db621cc5ca8e390cc2316c0b48175028a00b40cc869d1a6505168f3861b23b500b65df822f028a0afc0168429246a084c9154bbfa2a2186c8ac48899c02165c6e3441580021cd439d8775107e20ec62488791b9e204c41488271bea385c21d83ad082a2efc1cd82ab1d99105620a88891a3d3126382870b0e120fbc0a68879105237d443b8e19104e385c67b8cff19824bec0be8c490cc2385267bccf707362efa67fc4151a3e13040cc86d5046933de4a688771c321b6c4398df507de0aac7668443189205a40ba869d8d3a5142677ccef23de0b548044ce58d724c02668c6b90de531169468857251505de67b8ce0828b3fd430d9000800305143b7883b107e1dd439d87350e7205dc0008b15188a209c5f04c458cc6197c5f18b9517b926860fe86fb085233fc15e89a0828b1dd4a7a8144986f3ff43dd8ffe984f1edc9da8cff18320af44d0835b1fce15147f44c199fea15147fb49a19fb615147ec4971a9e653220a2c76f107620fc3ba873b0e6a05dc00085f70736209c0a2808710761dd439d87350e7205dc58a86630cde1bb4373897118da18c424283d7029a37c46718a5d11b222dc09b80b1017a537c7244887829a18c2000cb15179e0e6c0008c45186e35e46ef8283239210ec181c8291c01000658a8bcf184e377c000809b18b6020c2248fbb082a09644d08cd080032c546138ddf179e00046bc84a3073e3394a0a93c51b6634cc4438e0080032c546138ddf179e0bf414183a3098e51ec66880bb0606032c81b904904c2105421d8001281e3802181cb15184e377c14182fd183207f43c684291c66302c71f82611ebe0c0a686c6ed236933fe7e485451f9533de37d81fc99df215c80591f305aa4a32670c55d0aa64a1c16a91e88eff1dfc65e82bd1eb532f642b8fd28eff215c8058fe30a8a1dfc8094ca5a82a13c425183a299071adc091862a98cf329490940cb92c6032a61bc4a1129a13aa60cc1fd085230647e88ffd057a3f8260ccc1905aa0b248e14c19a3c60afc9194b2585b60b548e941778e721cd439d8775107e20ec6708c670072026c41f84f1107620fc39d87750e6a1ce46708c67007230643ae8705164a21dc61b84c7073e302c0bb8cbd0c0600045d68bdb19061fbc2f092ac9907155c30d92c0986f0e8c61b86031905338659287350e761dd4382883f10761d746708c45073e30dc677887710ae1f2c5ce8829177626ac1508603248933be3ae883f0e0a2c946708c3710ee0512672d415082933863c58c0b10ee33820bbc63107ae05dca6f8963012933860a28b8a999f1afc3154cc990ae1eec8008fd3203e0af41ad8fe2997b05145e64b258eea2c943c48b4110ee32ce0a28bd4964b1dd42ff8b24994b4a8415e924c98df4a2c15e9238964b20ec41f873b0eea1cd439c8c67007231bc60c875d0e0a1bdc641949910ee05145d68bcd17aa2e2c2f08b250101320e641806b2719320e3db8c83194a0af494c87c3253d329604087c32421320e92587c3248531be633809b0071319e63391ef23c6484c43b855d005e07ac1094c6785aa0afc016928b254248cc2ae88770852084c0eb91548073406c8048fd11ffa21dc01c82bd1fc210a47d981d9042615148088c598efe314641794b68427186c10942e3802a0b8a622c4a3271530de25184cb0b4e13ac1cf87b6984f12844a684ec983325349654b958d6e2e52605c6b929912fe635c94650ddd2e563158b318d261bca592c78d0bd64b041e19298962b129c4304aff8d6e4b9a504c4a90906282211ac105290a08d2569c413290a18ca561c4d30dc6514411f81a31d392426195890921a1240e35486a316ba240ca75887d16ad2ace26a886e95631d7c29b4aaf8f22075254ec0f328812a260798e6694bb125c10d4a45852a0a5c00487030ef5290e2288f3492df093c4b7479789621e5a1aec4c106b92686252941482d705ac4d049cb8d6e1d3a44ec4971139261e27a89869353335432e8cd2934b386c3378c52932b126c10e497d836652ca4b8c6630cd23932242c45d090903d60b480f492df12f4319446f81da11ba4b1c0130012036a3f1ce290cba38b22dccd450cba3502085c5b902163e2408e90208b6f16dc3f1495b88521942148c80905221d224a6c47d08ea0faa00dc01b001a037a47ac27911e924ce25483311daa0cd2497c4a127d5240e35386a916c523f62558a5c90731b9441c46ff9f72463416691788a3f147c37f48f584fa0cc2477ca43281903d630880f4917b3fac164921e9127224c62686651c49224e335865d189d21a64348c690cca3932434c66b0cba31b2352c6a90d4a1a8c66948398df220e437286f9166a09745a6483982c6092c599475189360e2c3a8451f8a3e20e416382dd1fad20e628f8fdf05863fea1d8c0bd18e103d61d880f490671a9c35486a519b101c6038916a8fcf12a46c1409f9bfa252c7164051813e014404f8c0104ba31e204fc269013d014612880508fc71cfc5ca411189a220cc9b2410b8222042c7c147ada11e466c086903c8ed702fc05d8c7c87b30f6455747678ece1f8c3d682c105b21daa3f1c76705c20b2c3b547ad9f8e0b348dd47678ece1eb415e82d50ed51eb691882bf1ff51d9e8f091c105923f3a3a9c6e51126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41e25cac6d90ca52bee22c892e89c3131c9ed44dd89ba137c270925089bb465c26e918695db2bb412f824913a12bb64e482531479269636e8dfe9343134ca9249978d164b323e5c0110032150404a87ca9317154c2b3855d2549254636f869e929b15142a89006911f200c447494390ee1884596488f89fa140ca38488995da188636f86208f971f2c2a2855309fa154480385410e121c443bb48858ab6403a3e5c7cb09fe1504384871109fa400c2ad8777201d1f2e27e84ff0a821c4438485670aba1ddc952477f8bf22812382c4d3047d188627f85030c411bee05e92fe8423128427741dd8db64c22001c21103ba000a37cc7031c611a7634e91290c8646c234ec6410c7e44c231ac63521ca186c87446358c3e18748d542b58c6a0ad2334c6bb25ad193633e81848c0b012444245fd940a1e244f845f78df220e457d8b488bd716eca008b49178e093c5bb455fa7421d4c5a48bc704b62d82287c6fd28de2ddc5e3824916c1105e20b85fb1379141e3a18afe89d31134666441583024b2c0c343658f1a1e2c5eb4223894a088a19ecf3b05b20b348b3405d897a12341d684e300ba24d2158c25f09e50a160798e8e84e712b435d935682ef135c9654145899621c2044c6dd099208fa033c4a925fa3a8a01cc069007a2542016c64d2769000601687390e6a1cec3ba883f1076019c044800119de157401c877f197a20bc16782bd1ed2215c66482b11fc5000604480670e721cd439d883f10761d74000814523de31bc03588290ef5051642b87bb0f9a47cc93392b1057a4e4c91d400180ce0224016873b1076151400088570f761f340a291fd24e24af415e9393248105163ba875d0a75000601685450e6a1cec41f883b00024ae41428c66800300b42a2806710f2022400087390e6a1cec3ba883f1076186c0a291f9059e0af41e1926f247e4e6404d83a9007a3bac3188dd2828b209c4d34089907620fc3ba873b0e6a1ce4033802d188a157404485450aae1d740a2853b2525051642b929b06ca4a52044cf5b0071019e0a2802d00021ce439a873b0eea20fc3ae841500ce0cf40bb850f0df60dd42fe808903fa314a0bbc33d082a051401680010e721cec3ba883f107605dc62989a50cda09ca0bbc17713410cf620a8145005a000439c87350e761dd419e84e90a0e2fe4717855f0135141e3ba86030002019c1d483a705e2051420a833d0d3a376421d88291bf913a60a2841500ce0cf401680010e721dd441d8e2309d20e9c1d4860505e22e5434e8e291bb210ec6fe882f0cbe38b2274c02d0bd6051420a8067067a000439c87350e761dd441d808109d2026c1d382f10abe38bc641869d1c52376428383c32559157e33486631c5238b4242882f1bb210ec6fe44e99ae61e3437b8d0d1c5d0cf601680010e721cd441f833d1c4613a42de8bc9007617dc4c092890a8a4a3a274c001005a1ce43ba883b09d238a45ca860289d3197c4138e2c867b00b400087390eea20fc41d85950bfe17ac38292891c521514318928f007a2602033c415028a00b400087390e6a20fc033833d0f95019e20a81450002019c19ec39b1791019e20a8145005a000439c87350e7620fc41d80671ae6157c6ec843b1bfa20bc716865f0cc609ce7148b951c5d019e39d8739005a00040a2841509d209cc0338dd9050610ec8e58dfd0a8a20bc4d391cc84e71ce439d883b1f8a0cf413944e985aa15748e54067907e20ec39d894d1d3e0fbc20a8145005a000439c87350eea00f40338097090a38a427486691c46302c71744e98f1a141c932406780ce01b4034806b06da13a46d78dfd054248742a2921a8f97530c92887cb0a8a0d9492947cba4b21f2c92a4415828a105443e86f706e11c162f593ee8d3b1dd404d87350e7620fc41d83ef0952545c0ba8337012a302c4c545fd8e0a30dc4138c268beb45ac8bd82bf1f75143e6708c18882b1dd40a2887d12e20dc60058be284e700b439c87350e761dd4390883f107609cc9329259164a151415e8fef24de488c142cc51134d09ce14282830f1a0c1420a82730f9649e41b89260882b530c16a8fe71fe20dc6287888f06e109ce139925120b20af401d9399243509ce2a2850f1286265c1b8927104e6418a1b2c06d26d50cf67f3861b1fe10c0e92d861b24a1051601680010e721cd439d8775107e20eca6b859706561e5c969885f0d7605141cc8303067a21f41b2844511110d966f285070f1a0ea4932433d867a21f46f5433d888a0a0c8f1878d10fa390a181c30310fa3612181c30310fa35fa181c303088a21f46ae43038a0e17ac2fe9288828b05146b686691ae105161c781451ba6389c70e8cc505061bb41904145828a1e346e88e21050617d4a0e4145828a141c3348e20828b47bc3348364805b000439a873b0eea20ec20a802d1c36535c2cb832b0f2e21849698cc11b9e38546b48e1302ba0a0c061878d21ee0cf4827402d907620fc3ba873b0e6a1ce420a869d088a00b443e8bbf028a0a0c181879710be1aec6bb4bbf90761dd439a841510fa00b4181832b10be1aec71b402d907620fc3ba873b0e6a1ce420a869d10fa1114016832b0f2e217c35d8e371aee22261418144805b38fc2228827299238fc35b94dd1c720574016910f0c364452016ce3f0d6e38e40a28e3d0db60fd4330802d031606649de8d328d3b) (q (ReplayFast.packedGroup 6 0x2b1e00589fa9587218c345869110e24c5c2064a9b814a010c0084a8f8d761b7425992cd241a54cc8b8823f014a0042432c4b11da61e5c43287930e3d27a63b188650efa27a2375c8290dd52a163be87650e3d29ce123854894cf20a49c24a4f9e164b72008c01122dd242600889089483004456147e780221f9a33bc0110ced0d0e0088342835300440d445438022150a51bc0111ed90dbe008836e945b00448c8416d802205b2513c0111d390d8e0088362941b004473f432d80220cb2243c011090d1036008840c855f0044157477980221de2502c011269127e600893f093d300449ce471f80221c7a012c011004927462508ada93871b7c413886c9287250c3c587891aad250e6f3878d1abd1d863b08eb2920b01642a9913c8907120c23c83e88e2f1d7437fc0010eed0446008811106dd0b7e37f82df1f7e0b148bf42df85be0b1c7db4099899e06ac22780988023004438b489f8db621b2447c6e32755008e2658022859f0b3c8e991e305b63f42167c2cf1ffa0b4492c42cf964a0b3c7f74503840a1222169cf090a060b3c16982bb2461140e28182bd148122262bd80948f972414278477f899621ba310d4ed08be53e22bec2d105760b4c7ef452da37647241628fc68a074864160925689ff1b5ca0d881e89c3506c56743d187a225ba18cc38d0506411a18bc0ef13050ad624d83168047129c275401f8f1a227a00cc39f09c1004600f801109ae1b8c0118019189107760c780ed20f1007e43e8011003e270c4f484cb2a0219944fc401f8dca007c30085e510fa0ad4008802301de077443b8af70a160c6454d8a4f072a260a0eec0110996540427f887703ba28dca75865d144d13fe51681dd8cd619944a194eb1635007e15a801f003203f427f80ef0bca00440ee909089ff179443e82b5002207740118019138627a42659501037a27e40c8912a856b0ad42be43199dc212cca3f42b58022283426595010cca2a120eec1dd141a099c4e841dd84aa09444e140118022077461b82b50bfa27a412a8a7283bb0c641ab887d03b90d5e22f84f125be3292008c357002213f626594ec80230d5c447801110fa2b9a008c87d00210d5e1ab862111121974596435791121f2c3108b2d0d9a0d5c53386a9038e1b9427e85031646251c563877f140a13fc35f9347063205345478a5d11a6237c4af894b15ae50cc3d580ef0baa08cc296913489ff22245898aed11b222dc4448b130f962c0c27f84fd140a02f41cd813700fa18042bf4aed892e13cc50243578bfa21f41ab45fd899651ea2bec87d14e50ad63728aed056a117c2fe857d04c227424cec697133917f612a824b13d2117c2fe4c49884a08fa622c425277930de135825713a10c661048318984f135ca804c1991be252a4c1c6a904c2260a2e9c0f10ba52fe6268845510524b24a1f4b5989862b4a578c44305060eb49b845db903e162c07985db28812b862618cdc95b73c4427549479016251a54fc7ef21d129ee0798b588b4b17742d24a43a90a3c124e4c4a1139128f60a68e3a93ff12cc11549f389ae54924f8d1d7238e0b147e949d789ae3332215c4c5085527262648d12924b116c5c1435791122bdc4478ae7002300441ab8af0911321dc38bc011001627fa388c5d312be234a384cf5f0be917f649289c88afb249451e441589a2290a0eec01115e2077457b86c115ce0d5e32e888883bb004443b8af0824f03f4795411d8d2e1bca008c0110afa1aec08e84810d2e11ec855411d8d760772008c6f718162b6c2be87170e12008c00884fd003e1e7c06e85ff0af617f400381dd0d6e047450289f3024e46a443c861d13d2439c2658414824f2b6c38b87090f3e004400f80dd0afa17fc2bd85fd000e04744e481dd0d6e1b6c01181270e2251444e88aed048a27a44e184cb082a21c441f81fe824f1c5c384879f0bfa004456d801f01ba15f42ff857b023a27c44e486db024e514457689e909960d5c27841278032007c07e80ff01ca0dac53d89d70186049c7c34a7b940a526443c89e8824f41841629054823b04744b8871b0e220486090811b024e4182090cfef02423e1a4b8c109021e3e1a38dcf9502364092388c019003e1c4208ec019003e410c7e08107023a42548c7871181fa4b7c07f45fd8afa17fc2bd801115b6007c06e80190bfa25c438880fd01fe4b7c395871b0f1229ea395c7cd20751c4656d945102161c445338b13151e02f479547118f761c5c38887890e562fe43db909692e317f4008801f01ba2a7c570945112e2299c1238a8e95c3006400f80fd01fe434407292df06d61f347c29053059220fc82b4a9f8bfa006427e801f023604840848ae101fa03fc96f8fe70b3a1c6e589871b29322a7a570c7170e2213f47c88f8f0f7616747cb8b130e561eda53dc0bd14cd1cae54f8789073e1c6e43c8ae08afb53643e5857d0e3629ea2bec71b29b215f44f48879140915f638d84ff09fa15f42fd94d90e562b6e10386bd03b91cae38b87090f3e004400f80dd15b62b8457b8a4f0f1202f482190710e561f4453982ab20c12b6e43c8b1314ce097c05e90430f92410253dcadb10f22c0a529c811109925c63c48a7b048e294a38dd4c90d6e1aec4b887090e36132c42684ed094220425fcc0ef14f52a7e3c4878b153d25c637b897108be13fc00c801109fa02442c14bbf81de) (ReplayFast.packedGroup 6 0x298a4c4c877146523d6560825d142117167f282bf243116ae38c870b0b8a16ac38c870b04f60aec3d091808b8b09e438c870b0f4245d22d5c7a1231d144e3ce84b111e9074e3768a2e833b1c4c385877682170b4415d8fe2800f001c384870b0e3a53649c0881103a6003c0108185021628445118a330fde09ec13c85130d7238ec503819d02ba43ec15f91028a2728cc38c870b04f609e43cf8a1d0f12493490982bf2035074e00780170121042e003870902164e040078021030a003c00b80910b8a074a215c1df03ce07a47d141d382c2005c01081d308aa06ea0e9c017004210ac0dd816183be079c0e98f9882170084003800f0e122b5c252817f0b56536438c870b0e3a042c36e8b2325ba1bcc35c94030f4e2a7c2898a11140e288c0ae81608a2718d455f8a5502aa0582085c709000e042c22a842a821716ac007801d0e122b5c25280db0042001c0bf801704f206ec08584e7285a28444df8c51206e409c1e0903c8217008400b800703761c242d5800f003a2b5c25280db0122144c4c480fd0215144e38484f104f609e436c93010d1a144c32a4ad78e122a8613e94c90d221eb613f87ac8b5716ac38484a329b2277660583f78e321c2c13e827907ee27163cf83369313001ca6c89dd137e27144e64709800e53644c48ad7270228545798ab90e16003c010871d102206143848ae282c3439c87487ef02c21e3c5504c4582aa295256bc87929b21bd45004a9fa9b21c2c007871d1022149c31a8b1e931353544c4800729b22a7c56b887914952b5e12d82450b8a29ba54fcaf304b6298a4c4c007142a53540038a0704921714505470982b22a7a37ac7090b571b6c35e9301040e001c00780210e3a4b7437a81851312184c96684af0b561a7a4c3c7190e26261a384c00704f6003c00b827901221bac2e2846127f61c222e2c01700421b746224007a9b232f4a6a85c508be31bc00381f30db64ef413d801704f2007407e88891ce203bc56b400798de171422f94d5197a536438c870b04f6003c13c801d067a001c444874f0d721e7c06e82ab066531be2e287190e2620fc36d898790e231bc4364889930e330453745c5a9921bdca6c870b001e005c38e86b70b8a20440ff88891099001e65e827b04f20ea4003839d01893376389870b04f6003c00b8279012a1ddc19ec33d1e7645fc15f9172999b12f41298ace99932a2c1298f6e9983097c51c4007a9b22bcc65e87190e16003c00e8a970f420e543c58007198229bc4d28a4b01b612d405d9061262e134c1d24cc1952e1e2ca6a8971952e003c00e8a4b01b6261c05d90428e3725c438d4cbda9b232f4389870b0e3a279422f86f71982356c42686db1645330665e89e508be07fca6485c5801e00842e24cbda9b227de43c8a008b8b1adc35e8186885b1adc30585c525cd10ae13d8017004209fc262842d085527860778f2e938b28044fb89c50d6a2b4c26086eb13c110ae13d827f0855320e1d6932a98df13543db4c5b90f2298a582cacb10f22b5255ec15702b2291a549c00f003a036c28583f6930f261c12482531389261e525824713c926160d993e291331aec3a747ad89961222365c5fb0ded114e10384b3262d04363c58ac481bf043436580df07ea115454b83970f59037e007801d1302036c06f8c5b08a60ea206fc00f003a036c06f827b002e09e47af889912ee2a5c47984451525114e10384529133131482646cb91320434007801d071a260406d82070d96114c1d446cb8d96316a4c0c27b04f240dc81c82bd2079226622a83f5071a1eb61d489808beb0dec4c24305a1120c1484a442d913210b2267c78b1465058655e87ef16090436086816088a71314252931682c30fd40b0838d08a6260462d445382c2133c229827b001e005c13f82790be9133e0b087ad08a7133c22983a8899f02fc007801701220ea426284e7099e020c72d9316899f02c46289333143905860078017130e133c53487ad02c2024450780831cb60ea42628c6789ce4c5a0b0c375089e114c5498a97097a12340b044cf84f6003c00b827f04f2133c2fac5f50b320242267c4cf04124c5c27383a8930f0fd462d839b130309ec8bc827922d209ec9e8800f002e0afc7dc90af012a02444c0904b224a15040fa9189230e018432090e10e66261a62dc27b04f245ac8bd82bb2309043613d800f002e09fc13c84371ebe02442cc800f002e09e413d8f5f012a02c400e8c5b001e005c13c827b1ebe025400e82bd05ae45fc2bd917d021a03f484546cb84f609e4365917898b7459c16591730af6020407e90a68f5b02c413d800f002e09e400e80710bea02542bd80fd0f59314650380bb141d31261d69376986f10e446a4b2d8bba511a1b2c365170a1e245c6434780260d1a592c94d2005004e009800901b92bfe0bc8afe96474b744084b1b89a645c2388c71109e52abe29585d4870b0be455740a1870a02824ebc6e313ad2c4e41287b5156500462698010906b27a44384611894a1af49068b13259906d630881b50ca920c641a88310e3d2c4e0448a9b0fa90ef61de93e8960702ec4dc952695ef1b6c0a24a178c5e285c3154aed8dbe21b2008c6dd22e2004411f41db8d92535ca8d886503b52b9e36d86bb10e227a44394a9d953a207a56dcce706950fe61fe83f924510fee8a783fb227d2b5e545887914dd))) (q (ReplayFast.packedGroup 6 0x453493380db039e3d423d0cab9158a21ec56046f5a83e27944df824f1399196e35e943a812f51dc04b45c5aa2a171492382bf202d171616c82c11fc116ae22e8ab88a5b2bcc3c78adc87f327140de43f7938a001c97d81bc86a312341a8430590c61b143d141dd888a1d4207ec0db11222bba06fca971496030c56e40db90fa21dc57940c983ba031c2d580db03ba14b406387190e261c2c38e84cb01be128c1cf87ad07f22ad410380c91516196c07689f681bf0774063852d01b62cbc2fc83750e321c2c00b801d0f422a9c1fb8a8b04aa037c56a84c101fa09e47a180ef06090fde10487ad28a21294073898314c5036e06d81dd0a5a031c1fb8a6304b2091c5198a8b09921f542e2835f0b4d1716a5183a281b7036c1fbc207094a1eb206dc1dd018e298c296800f003a33741fb8aa701b60e8c05d84c71cf2319c4c043f783ba14b406387190e26005c00e84a3073e0fdc55a85fb0f6e03fca0b41dd8dea171429680c7001e09f400b801d10f221dc563800709520fe4444897125f619dca0f81dc92e3001c25489dc91130fe4537800f04fa005c00e84d50cee4c5c994888901de27da37ac5c50a5a003c13e8017003a0e944b88a0109aa19dc37a4a0193f614b24b8c5c5074a031c2968971037a27ea4b8c70b0e321e8454b878b12e24b7c53749fb90ee002a2e2c5c5094221dc0038ac693ef3a5c98b45c58a5a21dc550800a8a5b031c500852d0b8a279443b89fb08b6001a2e2c0c713ed14b60638a010a5a21e44f2452d9c9e031c500800710ee27ea15dc27b04f214b415d85c492b752dc4ad48678d8a219a4d5d4bd135621b2534c56b11d9265e4cb823e94bf01042b6945494ab000479248198d62162c34441c1801a00240e041cd82760ff40e6819e8443088440c4a3788a228da15dc375057527c62f389f09377082471a494d8aa62532142c37d0509261622b89848dc300f44dd41b58dc206d2229c453151d230e12d88c285631244158448788fe121a4ccc7951331291e2b8945e947f3d6474d416d91e605b2232c4bf1de90da62328368855f13341574a37899a28da4acc49f12b1231e25888c6947311549024a238dbe20c44384a1d894e132c41ac8352755281e0b987d293ff132ca8049b186f623d23d6c27d0f59255e282895683bb279450a8aa9002e008426883f9159606ec9c881dd14dd262626a84888b572bcc43e8b2f29aa16aa267c9310b490aee13d82790a5a0aec1688fd686a312f49e7894a824f1b7c26740c7824e031c4f289c510fa27ea093c12708a6135c4e28127264e2b1c0588453018e262426a85f9140d074e21c83ad2821049e0638a1d1446003c00e827d13fe049c269827f0412122425880db143a031c4e2835103a64b7c81d887d1361049e50e887d018e29bc52589c506a2005c00e8a931362049a4ffca1d138a031c1a88a39147e292c2fc89b113fd28fe43e8a1c9473005c00e80ff28a1288e43e8a4a943b2714563435186a209aca73465b943a196a063c4cb018d287613082551471031e25380c7262d283e05e88f4940f21f44ffcaa914de0e2447a49f186f603c44c149d3892e13ca4d8c0bb017a2a5c2858adc8a2717cc7988f2683a7003c00e83751362074c28980dc938b09cc00349b184fa09e41ba89b103a612c419749b184fa09e4253832f012d26264c48a6f139a09ac54349899312095c12a89e493132bbc12989fa91eb054c0768ef6919f03cc3d885dd21951c2635d93fc8b5706f459742a782aa112446740f785420a9c07b41bd837a1b64267c827130d0476348811c837b21e462d81bd04be28020dec4d90e122ca462d827b099e12a41fc8a8b037a16ac46988df1296105456a45ab961e1acc24887190e1609f413c821d016227120dec4cf09520fe454584bd1652316c248827d002e0084500839d0b5628cc0de896f0322237c76389351362138c2208ad48b570e7435c83f90db61c4c00b827f04f21bac22e8ad50dde0fac1f48cc92686261c2fd883b11da262c58044cf954e0e4c59486db18b6003c00b801d0dd62b546688b0f01c6220406188d311be252c54580e528a2232481d44598d724ff2208c6d1276d0fe610483f887f712f425c8a6c87f3135c98b43018d9227fa0e9c1d3073a0e4c4e941d393ca0e5454b417f82fe074c1fd914283a7100c1fc921882ff49741fc914e812f132c04b41538da20954237410d84963c1204bc27d04fe025c25380c70911025e13d82790b56074c278815309de12842528bf1012e2104003810c812f09ec13c8007012e043647a93d0812f005c007809702fe09e44c485790602133c0868631157a31120a9c4f104fa005c010827f13e2116495d84a1141e2a542448209082229a40dd815282ff003c01081f502fd27c6553800710ee2a8a0e9c5ab09de13c425284a1001e00844f88bf102fe001c13d82790216210419e80c50afa281c0ef81d293e327c45f88857158a298c0aa8a3293e3003c0108bf102fe27c442b8aa693e309ec13c8857158a0a0c87690eb058a3e72180d0e10602437a2d5c027262e2fc42d542c7858e3f3a085c9f10216489c15f8ff08b57128400385ab0942129447a4989800e2fc447ac98911ea291a4c4ca1d0042003c0bf8279131228bc52f81550311287651f8aa304ba283a503c27b04f243b487582c721e926264c4825d10ee) (q (ReplayFast.packedGroup 6 0x5cc1138225118a11dc067816b02fa008423a8f1f0475050e26980df0475001600284c9094a081ca6b9427062a0e8c244814301bd0da61b484088e1321f452642d18d820b4237dc6e3000d18461fc85d08053272401445d790fa2bd21a2c2a10689174600589fc8a8753cc379446d848a18ca11bc4fb09ee13e411b80ef0dae11b42a145ab92ba237444045a3aa0624aa280c9690bad025e04b80210a3a18b21fcc3f929e900462578723019a4b340698010846f03bc11b4459a8d628fc226850088a703cc11b43f98b5611642fd85d907f218444f7845310f2280a229c4d709ea13dc27c86bb118e039422989d50f56271c061878d0b4625544af8f030ba118462d586dd0c221bd635d86f28c230fe422c85fb0c2221e4588461187f211642ec861110f2535453245cd8d7a12bc39182af259916ae22c85fb0bb20fe42d589cf14f2173443c8a8c8b9b16ac1fc8611147613d427b84f90966535c0e5878709aa29ac07887b10ba22584498859f0d564c7453f44598b56173422c892b151a230453244598b9a16ac22c892b151911662e685ab0df61c241fc85cd0dea116458846fb939e1c2450146f58be618422e6c87907f31bdc2e683f90b4e1eac37a86fb1132280c35a87d501ce13d427b84f90bb217ec38589ee8deb17341fc86f50df70fe42d589ce8deb06f44e345cd93ce0fe637b85fb0bb216ac37a86fb0b4e1eac2fd85d90b5613dc27c85cd14f22c440de87d5109e294407382010d6a17444b088b907f21b4c585875514ea287c58382590e5117362d387ab099617642d584f509ee13e438986b3017a16844aa895f0ba2173407386d30faa540454147138b4e1eac2ec85ab0e26535451d471389ea13dc27c81bd0faa299407386b10e171e242e894190b3d1bee37a84f509ee13e457a8adf14e21ac43c4859f12aa257ca2880e70b9e1b4c6138aea8deb1b6c27a84f709f21aeca578adf14e21fe426b80e5118e29343d58a990d661e342cf895512be25fc2e8461189ea13e415886b30df508de27b84f90dae4d7c11b45aba9b2184437a86f70d96176436b870b15be53542d5470b909e080c27a84fb09f21ac447f8955298d1bd643c86108cef1ae49a646118db619dc37b86d7040613ec27b84f90bb2184450180ef0b9e25844b288f711d211b456746778d421bca308c6f30d7a280c1238a648b5716ac35a86b114a116ae427820309f613e4496889709ee13e42e687ab0b4d150e942892c8a5b176437b445189424f9a02dc05b17c5103605e846f01da0e2477b43fb88263d5c62443f989f213ec47b40078996129c362800687ef116ca75818287df190c31f915285ef0bdc05743c58092477a1b7c4af04510d0e4a289a2863f454c31f915a86071d740008d5a800f001c41a42d1800e287215dc00714450abe0038a9a84ff001c542427d800e20c213dc00713d109e6003886483b7001c0ed4011800e00420e5c00715cd06f600386108223001c08841a9800e24220cec007148105fe003834282fb001c0d4416d800e150a093c007146d042e003836e81fb001c51640e3800e05b206fc007144d036e003840c8193001c15740c7800e1de204bc00714090186003899e804b001c38f4021800e009200ecbc116b609245b84007818e032404b8006802f072c16282d12139003e87690fd0582442a003c0fd001e018401087130e161c7413f800709aa0e3c08e87e7152d003e03080fd000e0fe4007827d002e007426a867680c30084030839706fe2762030c02107062aa2010c127004210dc06d80fd000e1174228806114522a045948acd15d2093c24986d70982138c97193b680c3008406d80fd000e04ac030845108ba10dc06f83f907f605f4071810b0926138c49a88df02fe282c3308a7c82ff252c4b78a12821728cc3308b1e81c703f400380db0042117437a40df802e032413d800f04f229bc5658199226644fc15f943480431c4c00b934301b6037c07180fd019209ec00b802104f21bac0e28b05087e2ba43209133057a44fa071c0c901b6018415d87f122861c4c00b934301be03f432080c904f609e416982bb033a15e42bd86db130e1bbc41d86b706062c5a06dc0db01f9037e064827b04f2473490e82bd24a5036e030800f00421b7406d92dd134a060206dc6dd0192001c13c87190e1609f41fb92fb0de61ae406f879f25b5018607e8061002e008400380db08ba114421281ba81bf032438c870b001e00743d380e301be2a5c296906081b7001c064827b04fe09e416983e907de11d441d907280c3018413c827b01920314169800f002e03f4003845d01210186064827b04f2018487690fd057a4414420883f063d0186064827901b644cc0858061027721048eb4061839e04ec41f8279019209ec8dc8061277647643ab87db1199042e13c80c92266073c8e4817f07de475c1e281bc81b7032406d810b02fe10c60e781e52285042e13c83ef02160f1c0dec0070f4105fe064827b107610c40bf8a1315962b541fb887b15a1042e064827b244e0af492d40db819209ec13c80db0f4606f4420810a837b1fb41e3827f04f216ac3d68a33142221ec1f884ab037a28ba3d6c45d07ee1e822d5c5ab14291e8e0e781e31f5d0c7e13f827901fa001c36d831f07e1036e0ce857901b61fb430f8631163e21e457140db833a15e42a080c91082) (ReplayFast.packedGroup 6 0x41446c88d7116e234409a840b031607b209ac0e701f20d7c09a83330f9a1f4407d901683db07b421b866d14aa3892389c14d02aa37544dd8a091df116fe2df8cc68e17021474145bf862a36ac1c482991c3e1ae412c86eb01ca43446fc87ab0ec6166ca4580f10bd21e0437480b10b7e17ec70b8085026a22c4485870985420d2a374d2d10ab10a6612c86b50a9202f43c482988d075354048413381da04cc45888b311be24c4341846e8b57269404844138d6a104a048c0910b551b9e06f90f28a6714cc1a6409190ee02442eb4407875a101a048c0910b5519be0418fbc88a73c3c12193890771024643b8453012231b437181452766039441282370f66042c000866f10d238f40bf85170b0618c447c94c48123114c0148dc11cae383c3718145102631b467180911be2227421e83ad11a6248c20340919cae222c7078dc1062a31b422d80831e8e23e418880911f9a102a360cdc118da0c5422a8e0f06223b2c7b34453862a002c43b84528d4712e468c445388a6175e43e8e2c88a7114c2d5c00b0629114e18a84fd08a616aca4c831510ee1a8c25286d118da362c2fc85d71162237c9db93c51c1d1a8ea4c88770c47338c6c586a90bf23d022ebd52b114a02c49998e488b5721dc6a244fd84aa099c6044453862a21dc22944f7a90a2272229cc6d1a8a370436885f906390c861c08e7a863b03b426180830702196218ac32109ee0c54a3594510b562d7ca6c8bdf063a098c5e2431d89ee0c745a3857306290c7618a84f7064209743fc8b5e862b0c7418a8bc4863b13f427b845306ea1324251839f1736175c3ea808901ce062c2d38af70f56204c27684370639175e2eb8bde863b108418e8bb88baf21dc5f044fd88a613f41d284f725be114a27ecbe1171213dc43b8bdf0dba06f496e8b5f13922f645d58ba519a22f4a27bcb75064213dc3118bc489ef175c27e84f68baf2f8427b86a3178a132ca5185d68d472dd4190862384ae09245ef94d516bd175e5c484f70bae17f45af45d789ee0c8426592cb17562dd41258bdf0db64b74a648bd90d722e945e944f796ea0c845a3824516be0944a6a8bde88a7114ca6c84f688a72f8422988791789114e5f89387094251dc2298b5f168e2eac0aa8b8909ee0c841228b7501121b7496e84f1030611540e08189852a062227bc32117be13dc5e2825704c62dd45af946b28a221ec5f085abaa0a0abc993417b82f634bc052817c89ef132c27b933d16bd13de1908bdf04ba2fc45a34453894a4e1a1e7c6d70c91072e25881ca8643114c5e28321079d114e1e786db08a637fc5af44538b562e6c22994991711114e2d58b9b079e52bc5f085a70dd62ee436d878b0bae0d541af87d5004e2dd436b84f717560eb421d932b08a513de1e786eb1772130457b881309961284a7f848909ee2d1c1d588e30886063c44a45d7879e52bc5f086b509961bac5dc8bf104222d1c5788baa8b570f3ca578be115ee132c3758bb90db60cec2d584a31da20a8450d845b107a4b745d591830fde2f622d5c3cf0dd62ee425f833b17120ba41d183cf295e2f8424f86b50402213c26586eb17722fc45a3821117560eb446d8412879f2f7c31184cb0b562f841e784b10bae2e6c1cf84ee8baf2f7c2d58be1079e1b3c2858bd329d62f643248b750ae6175a324c7b101e6207c308d35d16590f3e5ef8b890c4616ac5f0861116be2f7c00f838f17a61b143ec83cf175518465ef86110c4721f45e246118b562f845ef84b3263a17f45ec85d78cd62d1a2d5c87717bd14064bd93b689f7117477c4363901a0d8c27cc7632916165a27bc4cb0dd652845dc93b7168d0f3e253849729d652344318bd90f0e1fb40ae8f050506236446b890712360f3c18444f5873e116c4974453a5ba2f62190d4d9062b21e45f0427d8216039211bc7690a0106a623a950081ab184437684fb01aa27fca8085d7096e135427b84531555035627d861110ee0c5426581a90dd20354a7594ed04f9035606a86110d520804546823714050c5657a8aeb0c22035427a86630e162b64407931d06562aec2588d0515320a0c1c7832115be14448b641a981aa184435484f509f20c5457a84f70e161b0419581a9118e1e1c56f8a990b56167a27bc5e50c210c5618a86e309ae4ba411f80e7031613da18ac611062a15cca75871e8baf27fc6138a708a034d0c9ca807308150ede1db8f7a89f721f430844f78da613ec27b84f921a2039440987ab0a0219222e8c6f929150fe6124881e81ab0fe406a85d087af190c954423b82162aca06ac0d50bae296c32e8a5707ae08ea2ebc0d513fe1c221ebc0d529d61c2215dc80b0f5109f613e866b0e3909f651286651631035643b83d70bae035413e81db9386535c3b281da84fb1b3c3fc8713040609f412b87190e1509f699394d70b6e1e1ca8d87ed016254140a684f509f613e477686e70dd223fc45691a512ce540c3118b0683b712cc4e1816d0efa076a018c27d05762bb426a80308c4713d427d86a30c451c6638c871e81ab535c27a84f7264e16dc37691a2819f06c499380cf01aa00822ebcb210cba1c8a1ebc87725861d5451a83d70bad1d56332872390fa0c5238fc71f0cd619944ff8b188e3f28944ff871d8cba28aa38cc5fd0e151c4e541865d14fd1c2e575865d15c90c5659589ff15e908ee43b8a6482d7)))) (q (q (ReplayFast.packedGroup 6 0x128c0a740c98bae394205cc6a3017208640f6846f05321ab406440cb8e0e232a064c6b9098e083c04286f708be2fc4a5086f30bf64b2c23b84790d261a543608941020a258c2d980cb03fa07fc0a08221038a201c3fe80c90e1a07543bb835b0ecd04163f6849f0d6a021418a8701081e18b42e0814d0f0e216c4db92d5020a087c1238558881f1474314840e8e03544c2e092ed11da1ba602081fe8d83211c38b884c8d5b02e410c84c7294602122dfc2470b7d19b600993f485331a8c05c8219098e07b42378085062a1bdc22f85d92596083c40a817b0db64b74336824705311a8e042846f0c22086610c8c0b08dd156605d8cec843302e423781ed0ab20214107831509961b6ca7f94a125ba128c070817b0f4a19b41238219208519b669b8d3d1a162e946764559844602120f6c46f181611bc05c81ed098e021418a845f102a51ec9658c9301c205ec3d28cd50f1e419c375855883db11bc605846f010a02e418a84cb29aa328c66a94a1094607b205cc08508de19b405c4683848e3cfa336c31529aa184443c86eb1bf2331c24f8d25048e130479f8f6f1c3e1b2c0438e168c231354839950b0f66036c000819d046e53d428c808f0b0502e643c846f0db618443728085038e0c5466386eb0172091c3798d250d72135c44590d101ca387c7ac8825017a1e249a1948b29ea3b3c2a0906b20aa19e40328759214502e66d5846f0dd637e418a80b91c3e1ae4365874f1c2e34940438f6e81731ad405e87890be602e43748f031a491846a6a846e8bdb12bc39845ab873e2bea2d0c39f062a4b642fc882c853303bc374428d851a0a622acccbb087632c2232c2a1069611943d588130efd14ce07780f119f913fea4295268447117c652417b82f602fc05e8c9282f735f405d8cd4829f51ac0d184c90dc63d64a288ec50412053c0bd89f91d9e1224111916306161c3c38a84e18f6e2ab2237c9fb06290da62fc8e4684331e243c58d7c829f05bc06982228127172c45d89e0810b02446058093062a053c716839d012631b418a814f1c5a09947248091010a351425e82191b8208c636d95090f5603bc36b84e08433024c0428d4518da0c540a78e2d1c92024407684bd04ca0da42688e0f0882063c10c82311026239446f889f122224d43d5853286d31b6c076826510e61eac27f4219897a11040c7823111ca238c46f8911124e24d41b44085812631b418a814f1c5a09947248091043216ac67182b1017a1acc46c88b7127e021471e84d30dba434443982370f6617cc2c581370b42036c03e85050002160a10cc09318da0c540a78e2d04ca39246e085ab0432338a0a7c0931c9231b4048831508de053c2ac8d450bda338c05e86b30b4e1eac3e680ef0dae51f22f6c3150122024c636846f029e17b41c08dc08ab30c54048809318da11bc0a78375099213bc251838d1b15053e0498e4901220c542ac814f1a8917b60498e4918da024418a9215293206dc4bb8d8b0f4a1e3475d414f8b4e53543d5814f19c515660498e4901220c540de87d519c6039c3598559293239746c545598126392404881bd19c637042ac82b51b15156604880890faa132404984a30d8213b2237c259049a338c0de8d44829f02f4077814f08c63d0a1fdc8b11166398445c846709e5024e43c809281ef12f435140118d7a004206ac0d501ed056e06a815a869b035443f429981aa1c02146c0d5111907b673b8c928127024460580928267236445b89e08127024c62f8133189e024418a8789051a2fdc05e86b10db6276c4ae88dd14e630244e4949903d90a3626384a5242a4cdc8269499278a13bc058814d08b6305c6218375143230d20f6d2dd186a305c5d28c648267024c0488c4f1816309418a838929aa2fdc35a8c5f017a1e242f980b918121b743ea808901ce062c2d38af7114e272409987ab1026310c61a834f182d04ce25180890faa1b7418a8bf718be02f461289c925ba4f1461a8c650306310c22681c102ba037476582a1205102e605e82470265024e34180930172302c048414f8dae1c4205cc0b9062a07b412c86b50122053c1468d370db62bdc45388131c0a13040c785e901de0fec2e585ec851b0a6418a414f81220c5436e87d50112272496e94990c2202f405d8d7c817307b4048866d01aa0c5412c86db0b4e229c3d5828d161236dc69b8e050712130c076818f0462238447288b9122224f42ac810506960d343d780b30172053c07b428d8db6229c18a82590a9202f446988d911be22dc2378cfd07120a32237c6d708dd0a361468cfc88df11bc9db8da08cdb024436e84c90112229c27446118306096430887a501c2410c81381551285184625193c5038225cc9fc80831f0517b66be84f51bc516fe36b80ef0e210cce35687ef27d107b6048831503da302c66a41ed8db6229c65d85a70f5607b4640824d0dae03bc3088f3883db272496e8cb119b6126421e8159075a1fbc1e693231b79021604285ec81270c543418cc704b202440498d250db61bac96e86d71bf23894260818f026b055c11a409381221a0c66385bf062a17a414c8e1f04b2039486887b301b600043658e17010a04d4058855911b222dc38587cd072a1f446b7879b01ae024c80b4135862a096409a8d6f127a02ec1ca88d9116e1c2a09ac315010a434407287b301b6000412c879b0e26) (q (ReplayFast.packedGroup 6 0x18b219ac06900da524a16dc47f09dd0b168f5833485870b1445e82db058518860ff81190b05185e41586fe80e301c430b82cb1e95185e8b982bd22fd18461508ada8387070c7cd81e51f7511ce23981eb03ca3e822f8c69b0b6d0b1e04182c68afb1f7c52942c7818a15f41638fc285870b0c7ee45d78d1a0634a2486508b830cbc30285bd866a1d0419745b7a6da1222299c02101a602ba14cc2f30531120624c8497199511a660193e8881f159c2ad9004806300c406b850b0dda21f45e08c272a1e2db41e78b9287f3162c079846881af21f419340318b6e1b7ca8788272a0211d423f848101ae182c35f840f0ca216f401840d7904e1bb43728c270b6e4b64a87850b067221f42f383f90c0614cc06b88771c5219ac629453390ee38a46948dd91996290c29945bd900e210c39a873b074e0cc22dbc87d0dca18042f383f98dda309ca8780f582020fe206bc9f301ea059408080d687f34244147c0ef01e233d206bc45d09520fe414780d702ea120c1d3832e80f7023403d45ab8d4e1aa466541b18caa19440d893d68b430ed40fd4493892612445b1420b841621d22cfc041009607da28cc5190b050fe61fc80d1004100ce0198b5d168a05545d4459385e226222b2c0d90f3a16f22acc4af0042034c0b7822a858b3fe491782c524a915363c080ad0b2514ce0a98f391b351476364882b04f10636346818c89fb1e6c3ca802487f30fe4010446fa3be10042c1441590860f84425440faa7226621fcc9f90b210da60d8836881a70334069436f8b16185c2cf4369834e00821b0cb4b04a22de21a7c9f909110c9e43b8bc883b7209c0ed865685330334057868f06dd0a2e2f6823d035a195c0da943900e61a3401080a506dd0a2605e8f6a84d7004418a86e50a160da430082891cae09aa144c07f062a52642998101212109ae03f84cb0022129c10482190dc6434407293b3044213e43c18452800b0014008807f17e2220c310400580225414364807f26620014253831529d63b84a46951b1d1a09ac2db8289003616cc7a987cb10821bdc2c3800b0bf213f48d991a50cde156c62b428980fe004425393c50d924cc4a468ee106c25414a75826b2a360c54a4c832709e221047a9839b26f20312135c0150012061211dc03d0c9906e636481b8800b01fc0088573002201fca9986c91c7653ac77080051d1a05042a6407f80fe08c6a6c8010844712c498e42218f2e036a10ec0db156501fe18a807f0015034e069802080ff004418a807f04aa09ac1308d250ff2331a049c28905160a3203fc87d062a0044049807f0bce331c35482211ade172c00f80ef1c3e08746924221998e004418a82190a16349470f80878c0203bc05e903f0cda424203fc87d198e36ac03f89f11add01fe6d58cc700fe021c28580e521a2387c3d584f91baa1b3c07884970e21087607290d125a6056a10cc79701ca056c868409390fa024a0dcc1ed09aa12cc1038ee10372546ca6b87fb10021be4085832d28660bfc1dc801b060106e6259951b25a605b43fd81b883db1e5c13c8ed30373042c4128ab2812700443fc84b3062a3494368951b29ae1fec40081b91ade0a146d5810b28662acc6fc882502da387c04981d5817e3daa0dcc50b0f26387c06d8649047636aa0adc8210215053e2598ee1263a06120a3c7b1284904163f281470c2503de3cc87930049021e6d58cc71a4a021c2858e1e81bf1ec45964093872a024a008c01107360c52064ca5501b502e626982f1095e17b4050814301be05f40dc92e88143068c0b3899681270e746b7407f87120e746d54011817203dc71680111b160c540648ce3017601fc2d387ab0bd202846a282470dae03bc04940a181720c5404280111b1601fc0648ce301ee38b408285a70f5602ec17480a1029e35141238a7a829f53fc6f88af71026169c3d58089281e062c1a78e0e81ef0c5405c80c919c6097c0088d8b017603dc9048d4481ef02e418a80850022362c03f80c919c603dc082c6111b8103de12f82b502090326a6a807f8172394418a85f90022362c0648ce30d5209842e5862301ce01fa064c0850bfa0322050c0e701da01fea288d4480230214a55801080c3128c2b24011817238b403f83150142018412f825319c600446a2406189aa01fc05c8085062a535467184912a1641cc3d988290c22036c70780f71a8a00041188acf1ede392446f86cb126a38f49da84e3131610dc030884c814302e46e0831500fe38b40508d4501da094ca6a8ce30dd6383c2898e490d9638f42f486d70f620fe47b788e5112e154c2ea40a1a8d651442e68ce304be1d3c37b86b90bb2392415880bd11b222dc050410598163922059c4970439021e12a85f1141d01fe06484a3267602e47288315010a041496c8ce304c21aa42fc8b27038e37040a78d450da203b40a988f50986196447088e5016601fc45c8911010e07546f88a5d021a056ca4341d58f620d2c14f82a1082a383a0a7c0850446032605c80c8820b02e47288315010a392406481051a8a09540a78dc10b5637c40ea8ce3017a04cc4e941d58172394418a81051a8a09540428e490192053c2d08dc0829f1b4412a85f9081a17f46714105810a02e406484a3020a0e7c98741058172021418a8e49019239446e0810519c6098405e86e31d8a51447078ecb05423ca481c4105810a) (ReplayFast.packedGroup 6 0x116636994e2884f2fec12f8b4a868353541a04185856202140c2842708b2304459f8395189602fc3c488550f4a5144a35806f0f5a308496f90610036109222cc879084f22646298b4b04be2fec3758458830b061421388791895109e15881850d62215442785130f7e3044600849d040653545f780c30b16177436b85a5115a109c4ae87ed11ba087c0a686190d5a31323dfc879030b02143df818506811efe6298c0d04a62d2a1dfc3bf17951c4e2ee86d70e251ede1cb8f48888b10fc2228c2a89771adc317437f89760dfc7a447af91d20f523d6cc111cee2cfa308c0c315f222022a4c6b30f1a1eb21b1c0e521a208241b14085810a0ac22a3d2ab0aba405220fc98b16490fee5f78c4d02ba30b2042d4d9010a0ac60058b48810b0ac42a380850f4a0fec60a878b29aa1bac4ff8bf3187e317c5a180bb127a1ebc4698c1918090fee15880850f4a151c3c494d501c2410c106c20d017e02f45f3420d9666030c59b4085810a083460286dd09923d6404487d5094613bc2d386eb13fe1522106cb430b4e526437589ff0f56308c61f8c5f071203b430840858a8e535404294990946169c26586db15ee1eac1fd947709da107c1068be50faa02247ac8e57184e152622688c8841b0dd42f987890a9202f446c88b7132204dc3eb807d0ede0b34106833c87f71b6c2658b33166a395c37f92dd09da2cf459d8b45086e320a042d4990b4e132c3d587b70f7e0fec1c480ed0dd627fc5f680850c2318444a547bf97d2152437589ff11a6307c60c8c248f6f2bdc40985a70f5608b459c84c30dd627fc3db8b3d279223944718383054224444938ef306911ede37589ff167a252c18a47af837a36e22a3cc63169653545fd80bd0a8e03843d285132085151e6318b4b29aa2fec05e8af70996128ca4c8c2907120fec60687d50112039c0c584ed0a8e10844588c471216248c23243fb81da0e2405e83fb0a8d1eb644080c311b224fc2d242b1a7460ac443c8c4b0d621e243758b3f0f5a300422c8bef1d7e15223d6cb3f0be61bac61d87ad2a161eac2c58f390dae03bca2042b1a746314c3d78c0d0dd611645fd8491188e12e46318b4b073a0ac445c89371e911ebe62993a318c62d2c1e78ccd0dae03bc61488e52a16225c990473b8e760fc222cc0e5184e1af422c4593840e12bc2c947ad879e30823d0c827113d088e111872288b31b8c26b84588e47014439182d100a202a43d047a990fa330a3d0c6650ef321f470f426990fa09a23a9c4e928d50b4633280a900a21de43a986e305a219ac72047538ef21fdc02880a908aa06fc332826b062a34dc70280e102f6063c81844f999b21e2c64744118326064468a43ff976a02ec6b0405190fa014210cc447091a138a028c05104321fe43d04219882202a410c875307fd08663d08051024b0824258821909ae0394868946b09f2166c0928f0e8f4f21dc66547a1882202a43ce441181521de402885030723039486887630dc6129c26482091cae1cc4110821929160bd47878b15271e090a048c66501210146028822381521994002405181521de41c8805104460ffe1ff8665003e35ba111c779072202a411143ff8cca331a111c22311250e4637285f7015213dc1c883ff0cca32021ffc665003e33b21c8c665015213dc26594eb07fe0e44208866b19b50ffe25388a707fe50cc3458801291e523227bc66504d510463358e091bd213dc208479d8cca1e623cdc99d114d1e6643b8e2c8ef302a433280108ecf12849e2475d83260644688446388c613ca3aac8771ae51cd60c9819116d5140e37184d71eb251aca288209094e223c3fb80ab0a051cc625488050b2e1e5c3c98ac28e4709741338b5a8153543c054471f81c24bca0c2c4b30d924c9ca999505263a061238ecb4d01862d9238cc789190902a64ff80a88e270df417484c30b161ec4617470b97d6098459d45db8da2176a380cc8519e227c45bc434588860d12352c83329d61a921d8c0bf076114ce24f849918e9144e3c4878d183513163c4878d19e110b621680bd017e321a216cafd16a1036625780d8885727e429943e384be144a18ec24d06390f56427881883931b642164017802e07220e1c42b0385069e1f183d4819f069c0674451898a11421fbc45f07ed1206246848084d700c413543b790460eda37fc4a11a5909de1cf892e81ab09dc06a405d8872017237cc25511e91b0612a89b08d5b1adc52746a389362c0a324c24516b10fe61228ad281c7081c07141a98bce2d0a054c5e510fa02a461083010cd636a40d4931c815321f432480a9184e1b7c413820b07f209a234dc0b112ad192634d80a9184e1924a808475263a1a8c3358e1c8d47209c36f83f88d37309c05486492a0211d498e866b1a45192662586df1802209c1fc45c181862e02180c8771b5d09a643b8e2284a3055c6e940a984a2095c1348c27015221e460641858fb2006c0c24251984e02a49d28251041721dc694414fa6b22cb2054c6df1386309c02886c9264e5414a9980a90416053a14ec3951ad5011614e8049008a0c022dbc5b712a10d3e32482de865f07cc19e430b86160d3a018c9ff006103663e980d90b810b6e25182db065d19be84f90bd058242c2336d0bd1fda041c82f464d8d3612222c0c0270b021e1c3df464981f64f42314c68d0d16194a311c041007a))) (q (ReplayFast.packedGroup 6 0x3de40287d90e62165c3cb868b08fa1e4c07b80db108a1d6c43645998ba20df42cc86a38952117440288610f2e1e4c06d88468ba3174420e83a50b321f6436280e1207610b43d48d4d01762e5a2e8cee10b3321f46d7426384c6095c1258daf2a0e3272131ccf51a02098ca838c7286fb0df4385837d0b323074a75866b1b2916661be887d1b210df637f887d0b320df2229c393190d001e43e800708a617446c885730e1517460bb85d106c60c022e8cb931e42327413085d11b4e02f4070841d1d5117460bb859888a7001c43e85d1183a114c43e80070ba21a8c385c8771b311a8e003887d0ba21bec6c845d18ba227241be45d1939216666ed830088a701446c9437d984201446d3414786fa051a175c6e304120baa17ac87d0121026643b8c38812321dc6ec4007813221f4003809105ea01845d142f58122001c04c806121a221f43728e57104227ec6ec84b105e90246003809910fa02445d18573067d0246003809910fa114c04894510ae6039c1c486e50bce27ec22789831abd13de35482610e1d114e43e86e528e627ec3fc8dd8858732ac35482610bf23c0c2e541ab8fd20ee2003c09910fa001c16181ab16761c8c285833e8357001c04c887d0dca06ac616839113f630e20d5c2c3035613da17ac6e309ae082455b82f508a502466aa89f11955001e371809910fa0b0c0488b3b17461c8c003833f90ee2eba048c87d01320b0c0488c0f13e22faa048c09910fa0b0c26b95010dc61b94391833f000e0242227c87719690cfe04c838910fa0b0c0d586e3114e135ca808d5519560e9435180bb28a251ac39581c128410b0e37280290ff22e8c4fd8dd883571c2c12e826716a502667508177035621f4750809906c6035a04cc0991116179c19f817908ba202c4a384fb074e0394868884d0ec61ddc2bc857505850cfe4f9807f06c61b9432e8bc313f638a20d5cea102ee3a8443e833e81330ebc22781ab013216647b2840a867f1b8c26b8ed9067e0c9c43b85d08e1f17e42e545d1999627c46b94591a712109225ac58b115d0bae36282ea815712d405544ad99621974657433f895a135c402873110c2039419f85d085e70bcc2c84613a712102a270c7f90e4505ae43c8bae815b51ac0d1945113e61b8c10486c702d6275c056869f0c261c3c38a882109c11a8e17486a2900f23cc4778d2e8ffb455ca5e914087a312f41e840ab8412135c07290d128a202aca3547f18986512a04bc6bf012d0ef63d883bc8fd7522c3819324877b1e2c1749425077a24323f3c2cd213913460cc8f7306b910be268882908ae06960d2842e8fbb0eb4150894b03323dca1dec499109e26bc1de43d1849e0f4223bc7dd1fa6483c16691c6829711dc0a547e5801a00240e240ab8156243a3eec7dd05820b647f147dda4920afc80c47ad8f5a1f4e3e982d7057a491a3e9d20b0596470a3d6d29d23c60b0491945478f5a151c16582e11fc1151e92382c9202d0b562a387d305aa0b5c80b47d39ffa0b6494e4547a3c6482c1708fd0881f1f4c20785468fa7155c2b08563200d1efe7e081e321cd1eb694e8ffd059a48ca3d1d0d303ae3e6a3c8d0150aa2403234bc04b0a4518664e08eb510211786362948c84f71e8c86a81d71f41013e348869704f6013a2e6c1c1285512ce03a81fc88cf182c50b42eba1a20394410859b05d63c5222cc1fd272a21221c2c0e722410bb62f08aae85d74b4c98e8803065611dc23a93970f22036c012886f0eb6210a045c541011505b626a92d3054a05b423b82eb02160e1401242eb8ff64e5a152c70d0f6a0872151c4472616086213dc27b10e1011625986c914ee0112146d2f502ba2c7211cc58b08b104f61c187b10bba162c3c486b1109e080c36b84c3165a2ecc4b0896508ce0bac1768931135e23dc47489150b4a53446de8239069600d439787dd027a0a8c152828c8a27237435744278bba53421dbd2af20a207fa0f6c4d503d90d0607980de82eb05a40ba8020844350cc414845701fa211a0f6c1ed0d16542443887b304410ac60859508837b229c414943308ae1a4c34587b50f660edc012880113d6217a0c2d495108503de346879301ee217411087ea810b0214158818513fe06f20e5c0f101de2ff20dec1bd1686072ca6a8bf3048e272c60241cb837a3174a578c6316862bdca6a8bf3048e301437f8c3103061fbc0ae84e925be526427887a5182a20f43c5911e837b4e04a57834103961e2436e84c91eb202240de85a715ee4ecc212934f09d2526496f810b0f4a083483080010fa241c20e5c1bd13921b742648f5901121f545a58c6917f630e435585a7114e02f422686af11b2232449f947703950d0600894d50682109c36d8af7114e4ecc37f86090f120fcc289861917ca2fb42e682030daa03bc1ea84c111d208e2289c183279200cc28980c721b51866355824717fe02f43f793e9263e1aba2e6cbe503322fb2289c18327922cec01990db0fde1cf486e41d18da60742213cb4b181a091c5fd4341980e2d141238bf48397144c2d24185856202140c28341084e312c26b81cb10f2318a213c2b1010a06141a08427167e17cc36e945128d6135c61385cd03964b7403f8bef18a6313410086b3017a213c3c486090b161b4c4564427810a0ac40c2834128a251aca6c85cd10f2109a274c6dd28d6135c3758c2709d1) (q (ReplayFast.packedGroup 6 0x3242099d06507820f0c816906f10021fec17f832c821b050c32e810d02f604ca0a1c70b1af60a246b1413790aa19742e840e981d601ee02889ff0dca004403d89fb01d219945fd40e98dca27ec40c86650e16306a068c4cb08aa50cc41492a3278a0d6c97040c98fba329a03dc9ff0022014426586e508be17e44fd807b162603440648c850e1e33c427b8327072a152407385b90cc622cc69d80971a6604dc3bf93ab0a2201f452a88210d261a546678487043a20ec0be837300f216b2064c9ff0192117c26c80970efe204c074870b1202050a074c9011acd03464ff82210b7227fc064c70d0cba1c2c6c3407b80a21b944fd89ff002201ec06480d1192e0a1465340d181de17e435485cb1aa21e6c6b340c98e02340204bc7b301fa0324423407ba866299c3ad83a317f23b2451c405190ee03a403d85fd25b2527c5eb8051169501ee07484a310ee27fc18a84cb02a24e1c1ba839f00f653ac04b93730a99025e32e8b7280f7240c43b86cd16f22d8c5cf86490f362d2c5de842f2866229c08085e501e61eac349881f079e19744728bd717ba244444b80d106960bb42ea8097053e2f3c29481af00f503a643b84cb01d2054425285fd09de0e8c0dc836082a320e4a76837c81d321dc4ff831502a217f407481b904eb19945a5415193fe0c541dd86e501d2054425394eb02da179430088fb010219741418b8682a303a4481887713fe0c545bc8b63171a15245eb865d17ba19945a58221177a252c47088b90cc629745e7814d1ef223c434980fd275503a643b80e901d7129c1d040e996f22e341428b9e812712fc1d684970402549c05d82e906f6234c46c931b1216241c343885110a61a9c1a4830701ce03a407582750552102c049818b02a11c2e07784f6851b125c1dd82810802221c146454d862a15345a8879b16a915362a6870b07a62e422a6c79b0a9916fe2df8d9c864303c41904823909621343a280da8d3f18dc34f47798cba36a234fc65d076227c4662454d8cba2eda281cd610e22322a235c66518a5101e21d840687cb123480e421d96260f9410e438b8a9a1a7a0eec38b03ba0a0c2358502851b2c7452e425d892a0a0c1464091935a0cca012c7790122097401244858cba3312158c4d5128e121474585c90e8e0ac240cc665056906160f6816d030a2aca408c8771a1d1ffe43b866518511e8e3d188770cca1e6c60647a390ee311c65f87a31a391f76642879b197d1ed61a0935d0fe11e6e21d879a834b21dc43e81a48eab21f43aa472390fa1c8a3d3c87d0f4d1e8e3548648851b0eb421d828c8f37130c3ee40a38a2e028a128c3fb04a21e160aa8159198908de11b90d08efb074c3fa894a834b06946b9472390ee37f2268c8270362270a1d9c3ad08761342125c24b0765134626084d08c2305843d142ed8da60bb2281c49b0c2113862b9850288f71b5c54e440d8be610321f1c77927450bce0e384e085a3071c16841a983520212111c39d07c5013e23d804e8357071c1114025838e0092054c3bb015105260a481aa81a3034417940518b2a01422ebc1c70e4516ee34585d6881b091c2064327864e22e44ca85ba8ed721dc6f6437d86fa09541258b628e6309541258b528e1b337c32e8ce28797125414183ca8dcf52dc06243cb88760f2a306c1a51a5113365e180bb1ad906961428dae8043115c15684cd034a00821e3d02d078e41ba27fc0fd01c9114e78d934688671da490042258c1a0bfc9a341a3a28e1904935417d9eea4c943868eb88297039455b877d0655050e65f94eb196d02b605682250286068c373817c8287134c0a1823f02ce0284349814a87ff0e1c22943e5890e1e121d9c4ff13250ec66b6865d1add06de1d8876b19d1006e69788f3003606dc0e2427d8ffe09f21a7c3e508650a9605e83fe81ef00941a783bb01ee52643bc84d50e6100961a783bb01ee1e6c1a78223004a00c40df834f0a160ecc012826b077603dc06b871509aa3a2c0c88ec701063eac04d8e81054a042c4cc8a0c87670d3c1dd949901ed0d3e1a783bb01ee0ecc3cec7792a1e21f43ce43b3894234c21a7c3bb01ee20141d98ddb2a36007e391887d1896304400f8bee81f3126c4dc8994804b0eec07b945125be0eec07b80f909a603943d987b521a23a2c1b5802500020d3a406c2230ef11ebe3c485a4883f107c4c5894d110909f6404827c824f520c09340d985e203620d4c5ef03511e663d787f0856b21dc60641cb87021be2095c1cb236d03de37f80a90f320ad40548637000e20342cb87d9100a03dc3c9868d0d1604ac06d8e9310da09fc34e42b581520ad43cc47e990ee38a23ccc6650ef321f49d2471590fa082a15ac2571dc2376c391887d17de312c15a8c1081531bfc05446a786f650921becb7904c23212052c0a500410c9e35386a9190902a612b800710fa02a43cc8d251dc2376c663877904960f3a054c87d06fa02a43f4871504d20f3c12a83268e2b02a422e87148fd311741058715900a14fa1becddb10fa082c2cc837c8e1f33c405d8b788b7721dc64245998b7623cc37e43278b761bf4a83832686fb00c46ed8877050a35ca131c0f30279095e12b837d10fa364422f88770fee366212bc37d000e166437f826304ae09545c9426384c621ec67a45998dfe1662385cb9f29d62e622e8cca729d632822ccc8770b31) (ReplayFast.packedGroup 6 0x3cc5cf401f8dda21f40118045009e07b40dc816d01261b9430085e501c2007c86880e51042042c000809f25be462a04fc3950fa20a7464680bd20d9007e0118045009e07b40dc816d2a1e01fc04986e50c0217940708b1309aa40fc00f81bd013e200c195931d030a11e433183a91cea20842a794950146042a04fc1b7090a0a941e984cc812721f45c08b570a922f02027c87d008a008c1dd804f00a2309c03f8e570ff2135c07290d10dc6082455b814b0f06024c25893c30646090a049c69f0ef101ee0728ab70f024344412948b0296309c37182090d8a0bac42f87e10c25014637285f902020a3c07a86010a160e9420e908c809f01140118b93009e2db4613814b00fe19745e1404f879e0a145e0850b17010116376887d004601140278c2700fe21dc235404f804601143ce8023009e21f4180404f80461c54372804507c6203406b815311c222e444e87a725b21d541d281010be9011601183bb0dca0114018826b009e1b8c86880e509ae395c412882100f61e9c3548051021608dc000887d10ee1f8c6fe84ff075a025c21b8435051a024c33185852999024e300860309fa2482028c0230776011402786e321a2135c72b807b0f4e120401880d710fa17e443b80510fc501ee10484af1eb217b4050830a80a3008c18086a9009e03943d590d1104a011413586cd01ae1b9455b948b0f0203c4388826926fe02c41c080e8809f0114018802307761c54027887d10ee024c2c9807b0292027c4708931095e00c43f18a070d8605cc02882690d3618b2049c023009e21f443b80d716261c54022826b00621e9c24085ab0cba1fa41108723013e130447086831172198c13480b314ba5334058814d0a2223c4229879502fd01ee257820705e21354a1988a71052115c217937d055a1a2c34a810b01a615642de835f015d0146361899a809f008c022887d0602035c38a85f907121be4058826b0d9a2b8403e815311ca225c076887700621b9408087b1079e1754176847b04d214a4a6685890fc614449bf8583102e425a022c02301ae0eec3728755008a17e41ca8051004621f40228e5710ee37f41d680d70eaa0e5407287ab092a0e9418084bf05d25144773804e80a302ac05692df1059013e7718384808b008c06b87150da221f42fc8877008a1c8c027950f00fe027c47280ef112e24044098ab30f5618fc2ea404f834a1c52022c87d10ee1d5419c860d04421f8a011c9ff004601141c884e0808b0144011802913fe004402293a9009d014601180e50f56434472b84cb0dca011402884a304d60e4402789fb29321b8c33288130776311c6148389097e0a84203892912220d24173834b01ce090a028c04500461b8c9d980e500520eec3728051021601ec25394eb0df620040c182f301c206a430088fb01020f1c1068283182901ee01180e50dc64ecc028810b008a395c01489ff07761b94008804f13f619945fd8c1b09ee15240738c6310d2102c27f851b0b9a18c2028c02313fe1384022802301ca1eac72b802913fe1b94008804f13f619946238c29274e024c60d404f90ee09d2022c3570047132c028804f094a17f4011825504ce13bc15a81b9293e0e8a011c9ff009e00142fe80510dca008c2fc807b037e01140dc86c929ae142c3cb8ed302021e4c30080db0efe09fc06486650255032686790830c8e4322022c9ff009e17f403d81bf00a21b944fd85f9004600142658045102a0e7c06c81ab0c02311c60681990736451a022ced10202206407780c90332199483e82a11851008e4ff804f000a17f402883bb00f604340dc951b008a008a099c0f119f5008e08084cb07463b441cd802310821994095866e821b01ec4ff804f000a17f402886e513f620642fe84a501920eb44a588e11232199460d838d08760a0c4808f6b092a0f2440980b1029a3b040a240c98cca311a03dcc7b009f014426586e5009e27ec0a8404f80a227fc372804f094609ac9c38375073e01ec28582d10bca040430093730192117c095909081931a94a7580c9021a31cc0998c76821b53ac09b89a90f62176a064c6cd040203240868cf319f233ec4e9858b0c1210ec46e8f450d11043624b810d026703c421d90c2821b345407887b10e210326366865d019236d41448d9e819310343cd8e0280f7013c2519387073e09ac03d93730f461ffa03dc04f0dca128c9c3839f04d601444ff845f00f604344fd80c8821b132c1cf8ed108be0dd413584a300a21b944fd810d1a02347421d82a11a02040407890b2821b19740868e0b0f3636fa086c5f90d52117c36689ff09960eec08080ef01d204cc0868da4826702f435483bb02a6238433188b914ba05343cd8e071c022a2447885111ef20b9c112864c821b10ec1d9819914620afc1669081214243143f291de80f70dd41dd86e50bf227ec0868ca7190a1be4058807b0e190436a19882907761aa40998d0101e20432099c6a9105250cc1dd80ef021b03a4058807b0c32211a03dc829114e50cc5338847102e1d6c03d829302fd03a696880b280f71a2c3498401078a18b2027c05113fe1b9403d84a729d64e1c1ba804f27c20e8c0b682d101c21794300903f036e08340868bf2809f1b9403d84a7270e0dd4265804f29d601444ff83bb08be03a458981bd02da03842f2860111f6020409981b702f6043432e89a9017e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac139810d052e038425c843f009e327c64c8c87085a0c62027c49109c624dc45c84f31b26013c6a6412b8972329c6dd843f0aa9045612f94d929aa329a07ac0f501ed043635d827881ef135483940f582b6542a076c007178e2eec21c8bac81d711d431e40e980da14f2071c58b03422cb204cc19911be248c04c40df8da60804304895911360f5206dc83f23b1036643c8e4481af21e46a040d390f23212067d1ff0a724bc41da81f680e701cca2e40cd800e02e406c80938036001401080928167006c002823d0166549205cc01b000a543405040939386076c0678216804317f400d8005104e006c00280d3004202e417885ed095e06e436f84d51d0e17c40d8865502ca0da40498298804317b4257882f036600840c680cd0451034e00d800501a61474a86800b800e002a069c01b000a0a2c080801b000a0a2c2f684af05320da432b830f031a4b3406b8165000e006c00292d90bfe50ec069800b8016036a069c5ed00360014257822725b21484069409385e212bc00d8005040e135474393df27ea4d9c3d988ab06d6024c2de89850f3e1b1c2db40db800e2f1c06cc87917c5035e0b781670855034e06b860327ae159405080d281af1b2429a827881a7001c5ce8bd5119e2dda055c387173d006ea6a801a80b71e2c50c401b80b6520400d40a393da22a42f1405b815221e402d409986ba480c202405b800e0dc40dc801ba9aa001c05585fd00363c8404c80d280370284003809901ae034c02d863716ee2f1c5dd819901462e2c1bc8007171621541d2878b11e6006c3d2914a8147001c5bb81990daa12ac96c8bd5044e2f6c30480a280b7541c02d40d78132034c255811480b7001c6a3805b01ae001c71795071bad035e1298be281a7001c0058bac81931e2c3c48d7a816711d473140998132269406488790165032604c89a50142032435e874f0131032600380990ff22f8a04cc09910f25354059c0070016001c2fe8bc681330264a6a800706e1026604c94d5015b001c055c00b17390266a6a8007013202ac0058b768157001c05080ab177606641d684392a0a546c0a687ed0fe21fd4a0840ab870e136499394d7280a040454880f30f6242ec860908d0f9e115c40b84df24ad0286003800a813317f400380a10132168c05440998bfa0262054c00700162f1a04cc0070142533ca6c800702021b4c6938e21178e36b47138601040603bc2ef858b0c121aac04c80de814353547174093895e034c98a408790f22ef2028c13316e500c65bc80f11a01008e0778022804b19142e7401f81e62d42003c87d010e00c400f8025000e1fe47708d02800f00940438031003e0bd410580070dc609f4071880d08ba02e44039450804b00c405080250152203c028950f03da0ec2028c025012600c400f80070dfa0142054c0250142021c018801f1a0635540f680068143024c0438031003e1b9417e80250bf202846ed80e101521ea463c8395017e001c072945106be180482e40a9804a028417e8ddb01c2024c2fc86e504c202ec97940a18126021c018801f0586340a012c0870062007c17a820b0f4e001c61380c90049024e04380310dca035c0568b6d12062d5c6ed880f0b2e0d8c613820117822f0c3c38b8101c201fc36785ef0c02030c74484b4810f179443e80ab0126095407b845d014200c437280871dc2203c40286a30a7e038403f8601090a40fc05d809e810f024c12a80ab01ee00c404380d90062007c12b80a90cba1fa447e80b10395021e050803104d2024c12a822d0dca021c3d340ab90fa00c400f82f501260954050822d00a237440f681b91aaa02fc0554093814208b401880d7015a3b8437e80f70d46024a050c87d016608b405080f70062376c06b801f01d212ac96c86c702e21d5411580b101b503a6059822d014203dc0188ddb0f4e03a43aa826b0062197433187e905765332074c0b3045a028407b80311bb6035c00f80bb01b71b0412b80d9aa1e032615887e90cba01fa059c22d0062007c17a816d015a095443e8050815b00c400f887d174502ae372825505fa1c7a051c2030f3102862cc80318dfe00c204ccea7034100c604c94eb0062007c4ff80a3037205b42eb80a10ae630cc32e8c34814727fc04c94eb0062007c00380a19a12197468540998062007c40889ff000e004434080988063028c05580a10a1608b400f86e503da095c08085e70c0203b401894d7071242ec90b93268063028c00f80ab0142179c0f6825709960954135850b006253ac25384ef06ea1be4256865d017a3782055c0ad0156131c05080a3094e007c0dc816d0bce13bc2eb8375181e0c5c5f540ad8142129c05584c708be13ac1ba947b0146095400f93e102da179c0568c891aa60a246ab40ad84aa0c5c65481d5195902ae07580a081470284253801f01561cc45a993870146095c1cf816d16fa15245d340a3803e1cc40518b7d0a160f3c5d340ab803e0284a758ba90bfa19ac59d40a3803e1cc414240a18156128c99d801f0156028c12b838101da27fc008815311ca2444471892701424dcc00f80ac8157007c4ff8011015602cc04cc665013102ce0518255003e27fc00885fd089e092ca93825711a6237c4a5865d0ed60884056c8771b9902ae00f88771abd028e00f833e81430664232409f891e35aa027c0bb0631011621c83e48047) (q (ReplayFast.packedGroup 6 0x1f0c0d391e101020eb462a85b30aea11a42a0904923b600d40d740cb8196042c4bc82b8844f1284112c1b528c1081e1cf81510f0e06ac3c585e1026506d61cf84e7014205440da878703561e2c9cf8132836b0e7c050815109ce00341ba820708b606d2111c49b16de0c320dac0a1098e054c24a82830fda009c21b845508be20f402d81a7026e04f41d683cb02aa2474483830905ce088c09994eb07ee1fec244816f21be0ee433085f7036a0c52111c6b508d1081e1cf80a102a2139c1ba845b02a6115422f81a700b604dc24a8283027a081c0aa891f14324b5406181851e0204cc20982410bed00361cf84c706ea089c273881d01420894013800d1a0a1d0461e83d900120d4c1aa82f9060a088a006c4c7162a04cc22d8151093a009c1408295052e2a940a9800d0e0e04f422a845f0772069c09b8489116a081a112c7870449089e050839f226e2504828924f1a0a08942a3835b28662912112c15103561e2c09984a710cd088e26380cb0426121c1b984510ef508762f98328842f4c0418a41078e363f0482181072129084e3818f62841b11240a9420b898a33a43c58d3a83570d943e381850f1a054202dc05b0266054c0d381ab034a131c99380b12a0a0534364948d26721e1ca4c8375143205420d5c05b02664c9c0589505029a069c0a983ad087606aca4f815083571254174837705062984183405b834e054c252805b026e0084113815102de1fbc04c878b066502664d9891b0795016e0d38153041605bc3618a3d099627fc002805b12aa245c105816f0d8610f424c83ad079a0f2442c8857266202c42d281ab05064b640a8405b8052056c105816f0d8610f40c78499109e0eb4260820311be0f6c3f882e7034a0264a4c93311c760dd40a880b1029a016a105c8550cc227fc0084207875a05549a041e590f204ca0eec57b0bfd076e2bc80410a4907560f281a88397156c997893a83731b6ca0186f0826b19048d740858daa064409a4007800e02120d8c007120906be00382128357001c65941a9800e106a0d3c007177506960038b9c8343001c5e34185800e2f520bfc0070ce505f6003867482f7001c33c4173800e19c20b8c0070cf505be0038bda82cf001c69f4165800e389a0adc00716ed054e0038bac82a3001c5c5414b800e32520a1c00719ad04f60038b60826f001c5a44133800e2f8a095c0071799045640980f6821b127c24c8b5281f70bc49d7931481d72f24126824718a602e4665404f8dae1ed200bc77501ea013c868883f194a0e9c41d80e5102e43e455b878309ae269410480170d961b6c37b92dd28a213a42bd85b1271207fc0c381a712660d94167404fa9aa536400b86eb0ee61dd407a82b30d9603d4375804f021a1bac0758b7916d60a8443c80fb16d903ae37580eb0202045415080fb074e0e0c07990b0822b277c1318bbc821b03d45cf810d10f22e4a086c0f5173e2e5c3c48b670dd62e442d38af713fe132c2519207107e0044a50819916720fcc221915481f7001c37585a715ee27fc26584a30f5620fc08a801081d704045da8b7105420e0c3d880f321620d2c1d3891313fe239c1ae8010809f1e941d18365009e03ac07d8bb481d703ac07dc2a10706488a075cb6b0e262dfa027c0e107462e5c5bd842d071e418200bc6eb0ee61dd407a82b3009e03ac139810d0d7652bc49583a9052e15ec07d828f0202005a07dd0d101ca20ec40b885e81d7013c37587730eea03d415986cb01d603ec4d290d1184e039441d883f00221eac9038ca5046e0e9c09581331c460e241508e58826703c436985d312ca24541c4870882570e9c6d38daf193a0e6c2f98789109e1ac42c586d3040202f49378639115903ee027877501ea1b2c36d876f01f604ac6808cf919ea0e6c2f987890d62169c6ff87ab18e61f5c05e84cf131d04ae00380fb01d6013c37587730eea03d415986cb0db604ac2d38af71bfe27fc3d58813002204cc64f839b048e3dbc48080831b2653fc042413381de1b54a0d835c825704041d3828f1b4e36bc1cd90b10be61e2485d90bf0af6205c7c7886d059220fc85c40fb81d6013c37587730eea03d415986cb071203ec57b883f000e27fc00885a70f56132c57b81010dd60a8419083a309460456a50808507e6064c22187fc81f704041d3828f1cf503aea6a87750d96013c07a86eb01d6366c6d28c9b0b4e2bdc24f87ab107e16fc6528cf281d7013c36587750ede03ac07a81010dd603c407d84cb1bfa3444564813d1bed03ee00380f10f6217a41c480f50dd61b6ca8088730022481c36980fb022a32e468a8e07048e1ad42e5831d093e140ca518084822b03c43d885e907122cb44af898d0fae1e2465f840d1a3903ee1d38dfd1bee1e2485f40eb871203d437586db21a2135c072883f240e32941d38dfd196e3b3c6fb8789017a4182027c6eb0d9621e402794d901d6381ca6a80fb197d03aea6a80ea81f703c411140eb800e5364027877501ea0e7426c83a70dd61dcc15986cb05423aac41f889f20e6434423a847f022a481c07582c50662004c9a7845d01f60f740dd827b010904560709053036e094c8bc404f90f21dd407a86eb0d961dcc08a804f1b4a3674139810d0256363c6a481dd1935013ea6a804e82571b6c086951b042e20ec436404f8eea03d443c8115073a13641d386cb0ee6) (ReplayFast.packedGroup 6 0x117c22a845b02ee00a6014950d18f606fa0bbc1830b9a1adc23340f98f4a03e4105904282df500ca1d416d83fe070c00340ed83ee03b20adc40f0b0e01ea0a9c6bb00190546a11920106d9052e0008737108d051e295807a827b13040c7814a826f071c125413382aa055c6ac412b8b0a088403d40cd80ee517202dc41f00f50036050800b80b61bfc005800d1dc2016e006815300b60684066848d026e04ac0ad85eb097a04cca8d95050fda053409e81a7075a1df4151807f2a1e08a209ec00d0266546c02d81a1019a04dc19c8315100619840b7413380b6002a095c05b00161fe4006405b801a31ec02d41258c12074203dd4f500f503e60db871d16e103ce1158cd3017635ea076c161000d03462218dc4817f09245b140a98a46141c290407b814204aa03ac075063610a45598c1280b7016c006c0a9001a01ec030800d01520494005407b80f6069c00680a9027a04dc05f81a10abe124425c844101a206941c3883681a307b400540bf801a128c05484c900f61b8c4ff82410ea501ee72b80a8801b02a472b813d02a2126c0548201034e02fc0a983ad00f613240688133109e27fca35945101ca039c3d59077034a00343408137038217340aa818881a3129c99c84ed036a0e8a03dc0bf034e0544054813d034203b425c8879026603443a8818502da01ea068c1a70342054405f88790266054c054855f097227cca359451062a062c07390d101ca1b4c40987ab129224a44888897028e2cb40d2816d030902fe0d380f301a21bfc2af80a9027a054437f81a113e60c54a28839304021b4c07c8ddb101e1f642cb8185017e1804072816f0d421e1c2ee858b23ea182479988ac81f31bfc00540f3896e12e425f81a1001a0842068c13d02a202a4068813702ee068443c81331bb615240c240d1827a054424d80a90412080426b80d1030a376c099884f0d6a21e43c581a1094208440728375001a0cec17480f901621fac55b858f0f064dfc244816f0756236c39440d182a2152409e40a981e6061406880a9079e056a054c15b01a2130c09e80f3030a1acc05482010a1e1bfca56845f02a6122c25384a309e204cc0a88375109e030c3c782e904460efc73440d181e60614054815b027a06940de80d10a1d06f60de845f102a15240a841bd834209a40d381bd03c909a60d0826911c2252ca87807e84d322e4440887902a207b409940f382b603cc28781a104d20544285800a84d321e4142813302da0692079c0a902b604f4100845f09962fc427692cb0fee0dd400684a302a604cc26180f302a21ad41de42679e0a4c7c19940d1801a2fc2054c15b027a17dc054818504ce1ad4068813702b609ac4ff86ff062a0fe40a94267826605b428581a5050a0542054c0d1026e17dc0ad813d0d66099c0998269062a18cc1fc88e102a622e437f880f0152230c0b742698bee056ca8783cf0349099e134826684d72154005426993fe09a2133c26701a3056c26184c1097a06940d380d10341099e0ad8137062a1acc31983f911c2054c45c8267110206940a884f504d321e40d0426782b604dc18a863311ca225c36a834084c751ac037945084c3080405e851307a9096e963818c83c7078c2088e0484af1adc12ac41925b9050e3c684f8817f02fc0c280c3027902fe05f80bb028509465e1825b16b9076621890d503b2441204fc22b013e02ec661424b84a21e14655424390f22d8a115c0bd017e02b2114c1a5070e06820e5c61d0395089e70e80bd198908961128f93216e0afc8544225844a3e341608f8a844b0b643f342218442158c2b0854b201d08863c885670aa64aca10cc0171dae227a0f4c017292d048e346812283c301c40ef81e903c1073e0e7833c842f1114a178c2c84270fbc94b41e38822063c69b41cf83be079c7cf8fa505823e720b0c1610c22078c0e78faa810b0914042420d8e064d0a103cc79193a29241318cc2835f1b6432881638d1a4c020a7c45d030d052e0aa82450469051625c87b6824f14dc9da8765113d044635e801b042d032e96e8182815b04440568c710296032c3ea80e7295e325c2d387ab184e1bfc4e586cb192632246488c8f09321fbc6de86d3029d0446a7a814a8197032c646410b89721104132936e819702b4638814b1132042a056c0ad192e53640a540ad815a21e464640ad815a2f9c101814b0222323ca5794ff192e322442786b10f12032c35b8c910dee27fc19985d9192626b44da86d5127e0dba088c14b0d72032ea64814a815b032c64689ff192602b45a740cb82961b6c45380cb1916324ca878c8707fe01746448273021721e464b405d831e093c022805d126a1a1433f40cb82961b6c4538c8b09821b54127896f11be24d443c8c9704e632242808219102603dc1ff40ad82961b6c4538c8b0daa09340a285a70996204c33085011922322422d8211012e0e8a01aceb309661dea006c0a1015a06d40068207004e00d406594ef026e0834221810b034d032e06580ac8217131c25083af024e0faa065c035040e06d400684c7073e054409980cb02162e0c0a9410b8506112421d8137034e0884a19816f06b61fbc3e981110e6e484a065d13702a60e7c21d81a7019650ca01ac207073e05440da800d044e054c141849523c6089425384a502661e94109813d22d61ad496f815b02c6032c8f294330f7a))) (q (ReplayFast.packedGroup 6 0x2c450c8d1681af096405d82e481a7059c00786cb04d634f2051cceb16e60e6c0b3845f0f96129c2508d411a120a0ca6486b9014634d2067c16710f253646a0409da8d603948689451020a0e2a043c7d10f9a41c2018c45f004b00340f980f9004a4cfc11f8f0c804b03e40068025008200c460585208063027400681f303ea07249788031010e1a72012c00d03ea095c04e8025001a07cc0fa80cf01a618d441e934b00fd034e6918d3d2912035a067c09d01f2034c05e845d022218dc06740f9804a0274088800d03e607d403e80b700fe03e436586f70aee15c412b869d107a04c431a8c7f16e634d4248839d043904c636e93bc81f31174a358b6d18f2340c1cd8497043a1b2c69040df81c203e2069c00d01a615ec37b40d3813a00340f9883f01be1bcc0c689a701a5037e36c8ab101a5009600686f7001a1b6c01285430019034e34e807e817b02f48d78223234d02a602080a8817b090413a91a2810f20f4356402581a601fc04e8111001a536436d8025010e090c5ab4087810e02f206ac87917ad021e24884bd086e0e64271893511be252c22b8086817b19dc5e08bc90f124b745e1845d04ce2e8a012c00d0db619dc069807f0daa0274088807d004a035405e80ef0bd20e6c51884571bed035621b800d02220274069807f004a0e74248815e804b1b5403e8025097a0e5c077852d0cb1009636d867729b2330c665884f0d620e6c2f986d5040603bc2c58c6b1162237c4af88ff004a08ca069c00d03e602da05ec0bd01de177c09888b11166237c45c8463159d02de36c86f70de615c4791409d801e0444145809d0526003405b80d529b2034c63c40d580fe536412981a50be6080c075884f0d624e0410382a92a1603bc2c587ab024902de088809d001a2d5ca6c8242813b058c04682930516044400681f50566027405b819704ad02de15a81b504be091c05b845d1a0502de369860904be091c13094d91a510276145809d01be003204ec111052602dc986809d01c202c414582b3001a07cc0fa84370492115c22e81a717460ad426082fd0daa066406a93810369035624b83ad0d6608040ae86af0c123ac446988d7124623fc1ed813f123610142c683c9050e03520cac6d91b6215b40ca40b782c6023400680b7032f36c437b40b782220a2c00681f5016e095c0da40df96da5364060c87916f102de088828b05260acc00680b7048e030422b81a681830924a6c80eb048e10dc22e800f174601fc1d680de816f02dc088828b05260acc35980c116da12440cb845d16d2095410f861b03a6235a12ac28b16d22db430a811105260acc006859d29b22de415683331366074e48d81d308ae2daa0cbc28b053a0306088828b05260acc12f80bd018106560918652818310dc22b845d1a22340c1d6849702ba1abc46b861b262502de1458163001a07cc0fa80b708ba03040ae825b16d1030686c800f00fe190488b85710ded02de0fa811105160a4c159816303e6091c12489e3038e115c22e81a71746057486c902b032e06540cc80c1016e0d344b5817a82c70a2c088816304aa06d413482b5801e01fa12dc25f1a05058e0b1806d012a003412d86b70c46182c978425b801a044414581f302c60aa4134807f04b64c020b1c28b022200340f98255056a058c15442b5836a058e134816300fd0a760ae845d16d106d614e81b516e50a76123829c8567007412f81a4856306941298c7c8553331463f825316b9058e36c816284ab00340fa86b704aa003435b829303ea010459882a8855b0ab412f8b6916e61fbc5bc42ad98ea32143f78c7e85531adc9aa42a5a3ee088c8f642a3907a227c07b861885431bdc006416382c6194a14fd0350c82416a14ec25f1a450a66320863f22c90a5e931822324d90a56120925e8527302c0064111801a02e4088428d87360e0c5c9423f83e6003436e823f09a616c499f428b83e651aa09ac13522590a2690e8223243505fe2a0817e82f715040bd42858a821432140c5410a1109fe2a093d482e715040b941718a8205c213ec5410a5d01ee2ae807a84f31dc403d42758ab601ea139c56300f509ae333807a84d3197c03d424b8aa601ea120c55100f508a62a5807a8447151403d42218ace01ea108c56100f505469b1815083571e1c0d54137826e0fea0f4c6b10f5d049e0078126820b192c08241db8e72076a0f2c2730019074639c8696806301fca7580108047008c018416b82d62e8a007c00d2a1e1e84007882714ea4c0437b81af031a01dc9b58843291218620dec55700f5003e00686df104e1bac613800f082a005c0de86ef024613442dd41bd904e003c20a801719ca17fa007cce5104e27fca87950108fa11d41d3847f0f4209cc00781d11086212c40481bd240e4b6c20e41d1802e1d6c3bb88090e75003ea80847508fa543c37586df03a20fc41f4884108ba26ac007800703be4f420e8d50108ea11f43d08827037a0fb40f4884a837b0f7c421801713e906eea64800c836f01fca468010836b2d741248bc2834f2ec41248b54834b34841238cc28343097c129871918f9063e320863f229d062e95f91610cae190c03f8669002106262fd800a830b4514321927282ef0bc425184c7091100a600b86e102ee00a40a0c583025617ec08c402982824e5403b884b08be115422d80290376272c0c14177909a) (q (ReplayFast.packedGroup 6 0x1b6c37594d5176a2d6c35a88791782132ca5092dd09462f445c281ab0fde026442d413380c22dc400586eb001e2ed418a86d5027a53545ad406180c2001c00586dd25ba003c5e88661046101860998061178102765e08447013901761c3805d013b07945d340618016027409c8061170904e600584d72a4a00145ad820117ae127c427940f176a45c407380d51782169ca7f87ab174e0eb43409077172d04ce06a800b013b1aec36e8209013904a65a88b9f027a2e3a08fcbd716c6030c5c64021a5f6008208bc31500c606fc0c180330e6a4372089c18f0309011e2258046820b535400640ff84b2099466140f98dd6003206dc01d0f122d8c5bc824917910346928822324a5033e0da82a8817b4e0400640ad8db252dc4ad8b94814f050c05640a599be0554050cded02ae32d2045c13301590206129894a80cb49b43e4926e80c70034605800680af0a5c13a829480ab52bc0064047842e50bc068404381c20bc41a340058036001201cc0470b5e4fe2017c0bd00961ba2016c6ad001900ae01c8fc5005a472401582e123a100ae01691c900723f14015913300aa075c02b91d9277606c41fe91cd00c605ec2b5856f12d625d48e58081014e228c01782c9039a067c04591b921da04e408f811300f2411c84f80430149018e01c8fc5005644cc0eb805723b206c48e6807b14b2472a02bc02d239200e47e282c92372014c1258c592399014e00b800c805b00e47e2802d0442474403d91cb00a629648e6402d805644cc01c8fc500a647340eb80570072014c8e6802b226600b409493ba805b00e47e2802d21da014c8e6802b2266075c0bd896b014e018ca48402d80a6473401c8fc5005644cc0eb802d23a208840328569239600bc39382cd237201e43b680a1277605ec4b6933504fe165410a8006814300b48e880391f8a00ac89981d700a6473411080650ad2472c098818a80cb00b49f991d080c70fd4373402d80a6473401c8fc5005644cc0eb8eff00c609cc03d80f90102472c39c8a69009616a48eb85c30a4a46e430a8627005a47649dd87db0eae100c0be83431035018e02991cd00723f14015913303ae015e2b591cb026204ea029c0391f8a00ac899805503ae092c32081b102f647644b593d304fa1d340d2402b80723f1401581eb00ae4722015c0391f8a014c8e6802b02be472c03d857f000e01662fd80a10311015e01c8fc500a6473402c815f239601ec09f91d10c7646e43ac805704fa253c08b806280af014c8e6813f23a218fc06d405380723f1407f80391f8a057c8e5807b027e47442b7808100a6411c08f806480a700e47e2815f239601ec09f91d10ade02040178163019e05c44b693350502165408280391f8a00bc03d808b00a6015c84f91b9055e18ec0b640cf80723f14017807b0c3a43b4157909f019e014c045416380723f140af91cb00f604fc8e8856f00ee22849b4817b0c6e54a20afc13f23a200e47e2815f02c600e47e2813f23a215d40c6416380723f1409f91d10ad6473401585750e72045c0038515032d057e12584e5239904fe01c8fc50ede03141708429022e47248ec93030362473208bc03901fe3f12032c6f70015018e9b4817a80730a8401c857b0ae215dc8e891cd239601948e481d521da018c32086e12265018e01c857b23a201948e48577239615c48e6874d059646e40ea90ed007a514c37081c7226605ec031815e80cb04fc87680390ae2473408b8163007215c48e68031027e019487641638c6e19040b1413f807200c400685fb027e001a08bc039006200342fd8007022e43b409fc1df22d1045e01c8571239a045c01880658af647443a68577239600f4a2991b900ca09f44a7936902e6185430d813e82c708bc89941178c7e190408b91d8827f475c1f0823a8073003409f91cd0482474411191cb0f82076c35f8229010216a40818eff02c600e40db41638db23d8201cc039027e473412091d10446472c0ed863f23b220ec3564039827e473412091d10446472c3e082290102076c35f81030c4a00e45ca91330c8206da09fc53b027e020452391d50ebe474413a91cb02061ee48e9413f837a08448e5826d23a104a6a3a80c481ff079c8b4402b849601f407f802b0c8244cc21491b9018a0b2441f91c8805701640e3816701fe04fc8e58059038e15d404081a7085246e41648759239209f40b1895321da45a4451802b0252022a0d3c07d03fa07dc0b1c0ff00b2071c0f891330c82058c0d2c83f23a1065e0dc800a831b0414040418b907a475a0b3d1d102c71d340bd815fa2ee09f207fc1c701fd04fe0e380ff0a5201f42828583038e20ec8eb81318c361fcc9968170822f108489940ff83624762037c10101fe01bc0444105825245a207cc22100f647440e891ca813b272c04e40f1863e190410940d78532062a069c19301e233ca067c0cf0252044c84440cf9f6a045c7c540a384b2093463e409b8136033c691409b8146128c04d94ad180d026e0b3809b29aa31fa04dcb730106028c1cd8259013635040f2850b1a1234d424b821c81372dcc12c8083038e0e6c0b3849f043a2bdc375800f07e634d468b8d3d0d96064c13c809b0e2e3ec2051cb730736059c67580a3180e020c06b8d41093a53540698c7f1a6a096410e40d796e60e6c0b381e50f8e34243c380d718fe4cdc90a8c7b029a) (ReplayFast.packedGroup 6 0x6eca7f8a1b27260c0c09784a30bfe1e9404783a320a206743d6820b00d601c2014c45f024200a400780b482971884426412188be06ba014c45f029607fc0fe8029024106be0ff802903f9066e076803103f10656870918d03aa461a0bfc13f0b9204e208fc1a5002102ee08f817f045602ec66c417f823e08ac6c0417d8b822d5a05ac84b109a4ed405a805a82f706f400240a190ae028209bc0a110f204da0acc75d0322064c43c8d1c811702843c5808a814b3ad40a340a181420eec0ac80a480a303bc028401f8016007a090d497036d041e083835f024105be4008196824705ec091816e82f705ec091927a82f7048c3e292c482df1f443de928282531d0439e817b05b61e92091c7bb0f9a1f2493e409d8246092c04e41239fd209047f640ff81fe007205bc0b70c7e19048af40b787ae457205ac8ed03fd029e6428d291a7612441ce825f043901ae1b28247014d00ee0a1812f027100d609785fe805f00d401782a0806b050c034806d03a500be01a8031038e01ac047803d03f200bc31b803b0ede048c327884a807700ec3278617252100ee425874b035d00be018806b007a07e4017864f0e96212a017c02f060606ba017c031007a00ec047803f006a18dc0e3802f016a09d416b91e8816b4a94152911920d20f0430e8003117e25b40be406b806a00c431b81c7012a15c42bd806b03de048c05a92a5235e446430e803702fe25b499a88bf050a1ccc05b872d23ee066c95a83bb00be000c83440b5838e18dc018803503de048c1b481b3028602d416b91e905960b7491b925f12b63acc51083590d321c0c47582f6816b071c31b8031006a07bc09181b303960b2c880831b223a1ee416e82d72236441c05a90f082474a1c94881cb222102de05b92a50e5e4ada05bc7270e4a4a9a035c0b7012900d60a1803502520cd46d84035808200d43a3817302dd00d60ed8a5f008200c401a91f723ba079c04a806b059646f201ac12303ce141452f8031006a010404a806b058248b2091c1db14be010416b8123012a01ac0f5412385ae076c0a18a5f011a15dc0ca81230366256c0f5c2bd2479074e0e981e98d1a04e20f3c5770541077e3c480eb81d634a20ebc61d019d007e00f8b4c83a317742f4801c817f182c0e8404b817e2de200bc04b0b69003600b800c8043008400640ad815a0032054c0a9001902de05b800c832b065400640d781ae00320e9cb9500190746a2b800c80df01bc0064029805200320a0c1410019073e25d800c839b0a8c006411d823a00320d7c1af00190726118800c837b196c00640cb819600320dcc2570019049e093800c836f0864006416f82de0032091c123001903d607a800c81ef03dc00641b5913200320d8cdff001906aea14800c834f227c00641a58dea00320cfc6770019065e87c800c831f542c006418d95fe00320c5caf700190626365800c830b2c6c0064089811200320bdc669001905ce20b800c82db1f540064167939600320b2d3010019058e96e800c82bf2d04006415da9b200320abd403001905569fe800c828f169c00641438db2003209fc6b7001904f636d800c82771b7400641398de60032099c6bd001904be35c800c825350f4006411783be1efa08ac0a704b20d92023c047042d0436893864123310356036945c80b7160c02d40d181a214f402d40d1a686160a061c14724d902e616991ad0a3d02ae06882bd05110276110926c81330594a7a8165178602e436e86771c3a089c2ef858b113238a40f4895501ca003ca28895f0f5638940738c4081270e740554085803a0acc1584035a522076c943400b80164e0401a8099176e021401a809301322e845db800b003a117c04e94af177902765d2812f16fd0266375800a81271d9c01a8bb729fe02160038061801e198418a405d8afa1eb416a87031d6500d61fa820f003a002ca5784cb15ee003c18a86ff006a017430a806116f22da45d287ef02ba2d9425194a1000e0fcc0c181170892064c41e90d680c3003c18a83570cc2001a02ec0350dfe002c2d387ab099652bc100805d109e01845d4809b0faa039c042800729421a042518b99214a2e1a042c6ff006a002c030809b0db60fd42d387d5025a132c7ac8089001e083c0e381830382113446484f1215e003c2d3807315ee1bdc0b6883f0bfe11bc0e74061a702002a02ec00b17ba272c5bc4035801652bc01a805d27022f7202ec035001e0c540cc86d509821bfc0058af7102652bc1fa801d0d66083c086805d000e09141fc846d046a2ea447088e3029a1adc45c89af124e22045be87891b7a1fb43178027068a05240bb812880bb1bfc10780350996002ca5786db003a117ca5092dd09462ea45c381ab0f4a0384061843b20cd00d6007831509821bfc00584cb295e0fd402e8085000e528425181ab0f4a132c00594a10946117c5f885a715ee1d8c1db8035074603d400087ac80bb130437f800f062a132c00594af003a1acc5d783f9000e5284251825d1719005e22d86db101650a442680170bfd007600e8ba700ba1bfc5e0405d803a2e9c0f280d4803b002c04c8bd7295e01845b88bc1003a001c127809917ae027400586eb001e2ed418a805d11aa04545cb401d978202645eb83bb00c22dc4005809316b60074375800f176a0c541e9835117a20e4ca698b84813304cc00384990016)))) (q (q (ReplayFast.packedGroup 6 0x341718119298a016c3b4800f2685003600681c30096213402b8809009a057430c814680af04f402b8005006a067c0d88c61009a057402587df0afa12844e884830746031c19b40578096213401f87450dfe0a6a026c04b109a00340e1804d0e8a012c00680f9009a1c0c75981e0809b131c0ae804b124a15f2025c0530069012601281fc808318ac318860f00ba3bc201dc25104ca09646624037822e3e9a006c00500c5000e15085d9003a0414006800f006e03fc0429451000e0e6c07280730bfe014c1558003005e016c7f680390236417a01bc00d001e072401b8661017a00ea01bc105001a00dc43c801d000e0124690839b008101260038105001a00dc43c8cc301f237dc00781c9003a08b436a8199098208d40a685ff00a60e6c76d807d0092374422e81fb109a212c3f2939504e2016a024c0f91bee24043cd881301ee369a01bc00f039203e400e8e2319b2381c2488037000e012469d808111be24d40a24049803a388c1ce804181f217640729451025a17fc02982ab00060b7a01bc0f91c0e12e400e839d19b2124400781c90bb21104085819307a224d449c8d3b124622dc10480e521a2135c3b18813189210246f383ab00ce02eca958d80801b00140038105003a03e40078041006e078c0518049001a03e402b804b009a32e202bc45b26ea0e8c07a85ff0eea3c72006c0f9001a012c65c400d801e072436a80f9000a001c00e85d90cc2013422d800d04ee0c746da404d800a001c00e804b1b92020c153404b800a001c00e85d90982020c1cd8b0c809300740028007014603e400781e3039231f404182a70cc2341c006809a806f003c07c8147000a001c082801d011205b41318425089a4d3c9c488c901ea52640948037022a19f40834041800a001c082801d19b209640208d3b011205b4131803729321642020c0f91c0e003c0e4818b1026001400386d50a0219846f3800d1c8900ee06c8e1c806f0414070803b0f4a410c3dd90450e56007401b80df11563caa01bc0e100761e94821872b027604e496f8037074900ee00e80bb10f2027c0dd8037803a00140038133027e038401b87a51c8a03cc0649042806f1a2c330800f023d00be3b7801b005600dc017815b00760314200804d04de1d1c4de845d04e212a40ab8179031a171c30794e5009207ea01dc02b01f252da017c01b005600bc020803b038e015c0258059059a04c43e4922724461cf407a948a80b300ec017802b0ad2006c02082cd2435012e166804a80af00ac3b48765034d012e3de9224807700ac00d803b008352dc03c876d28460854a54403b80361dbc3e48fef00761d04062403b8036071c015802f00763f9c0d48fa10ede031430283e708b100ee3b7856905dd00de0c4802f824e00aa016d3950b424d12015c02b12fa050c00d876f00b600b422e8401018a07a4056402d80361dbc04e812b00b2052a015c01b0ede04ac02d802b080205fc0b9402b800a01fc3b7801b0056031416c8fe90c8218fc7d784291fe5006e03b800380ba00bc00d803b005a00c40358571006e000c00282b4806f49b488381d524bd000e02e802f003600ec0ca802d011e071c020926322161874001896d02e1000e01b9335117e0a1439087330e5a474493d829b00be0eec001905e808318fc017803b004a010493484290596486a020c03b0c7e017401281d5221a10a416590fc807700c400d805d005e071c025402f83ce00b600d8005005a00ec03f82a125e2030c00d803b25e2015c081824100360192016c0310036017401685ff24ea01ac12080410a4649ac38180e8805b006c02e802f015214a402b401b80ba0014018801b00fe00ec29887c1017e01dc0ee800502f6498488481d72315006e03b8637134e006c08983030345006e00d80bd03b5006e0468637134e006c018805d000a09a4034925f230e18fc934883b005a137404c80ce80d302341348637134e006c02e8005044646240348ec50372033a034c7610c6e269c018808d00d2025401f80ab005502362bd82a080ef1764150406ba4c249d492a81d5221101760f780248097494492b81a92209012603b81c502aa08340ab403d804a07f422e81f7000a033c1da803d0096012402e812b00b6050402c859f0a4e061c381873f27be08540cb85c5044a11dc06d885701de043c053405d876a4d14a2e81a680931814024820d08dd012e002807f004a07f441f88410ee60a849a1857501ae186c05b403d800a033c134807e80532ec40cc8b6c802f00940028111054206ec05e800f03fa07dc0ae812f00fe11742ff83b5039a014c421934500b604d40b980170f924c6416c8fc0804b0094014813b0e0900a600280290222009403e82a1006a01642b8857b006200f409e815d02c6012c0758111000a02143c48055831e1ecc42680f501f2208c8fd880900b9012e02a8879009501561298879014d00f6002807f026a04340cd884d07ce0b5c98c40358526057a012c00528d606ec09781530d1e0e9c012802900fe0a840fc803d00d600d404685710af6040402a8123084602e43d282d302d205d44fc805f015d01ae002802503f20a840dd813f02a61a44014807f148e01541818eb50b3621ac3c1884d069e15f202ac005074e1a74078811309b60a32014c02f02ca14a4314400585422fc40078029000a00c40a3818b00aa) (q (ReplayFast.packedGroup 5 0x3e4149801d00162db4014804e801702f4006800516ae2f24427800f01ca1eac18a800d17860a4c00e86b3040207442c58f030249000609e8293003a00140068bc90f122d5c005800f062a13540c780f701ea0bc400080210162004407d815109522e8c0138bc3027e06ac00c85ff0a2e010402d4027909e1acc10082390121004607b80f500020014006800b05e2063c26a8bc9093e0a4c00e8789109e1acc100800f062a03e4013803323f60c94426848900222f0c11c8955135a109c30d8dbc80231cfc008863106ce0522019c0f701ea0004002800d0016003c18a8033017a2f0a019c293003a1e2442786b304020014006823912aa26b421383330a0a0a445d14021801e0c54002800d0da60a4c00e858b03a2127c3c4884f0d6608042d288ad12ba181c30488dd1786087c00c814d039d002e002800d052600745c0878d0042041400580e102ba1e941d490608043001420e80f701ea00040828293001a002c070815d0f4a021a006c13d034a0a4c00e8049000e0114116802110f200dc5b184b904021acc05e8bdd001a0c5430481d10b161b4c0198093173e1ec4a2880e7176611c40714033852621e40248007008a02f4006831517ba06741348053011e08dc28c80f4801b0a4c01089a1047a06b401993890b62053c0064021826600840594045820a090c0608293003a1acc2498049000e1364124887901f2003c5de83151296238446f88b9126a086c440814d171a01140b584fb01ea0dfc5cf40459296237c49a8c37008a204c07b8092809321e409e806102c62f7201bcb791d8a2ef2019c1ad0091009609b8062803f04c403d401981fa063a008c13f2a75003601281f68017027c0be801c800b04f400281b1001a00d422a845b033e001c0078011041205b404484c902ce06d47ac80cb089a0704188820500de03740198177006e002c1158002801704f401a819f0022001400781b1000e059c08f800b0cc22d72008c13d02c604f400281b1001a116c0c1800f08aa06fc01a819f000e058409e81a5027a003c002800d006a067c003845b08aa06c400880030032051c3d5801f03261cd40c8804b04b231da00fc13d031620840068455006a003c00c80a5018e20f4008800505f606c422d8183037e067c0038661009a014400f404da0ea421c0509084803304f4006818b056e20f415080350aee15ec00282fb033e116c00c87a520a21d2407a40378f4a409c08a902e806704f4002800d08b606c40198035033e001c0418183034a52643d2808b006d003609e81630019012e00881930e6a064463b86d301a634742998710801b04f4025884b109a00d40cf81b1000a) (ReplayFast.packedGroup 4 0x7607c8001006a014c020863700ea0c440624013803a00d402980131086501c00a884d0526001400f803100020e9c05e805b137a031200fc045003b00d40298013109a03e4149800500020e9c00c800708c2079400e840b004e007a00ec0f9000a00d40298013109a0e9c00c84610526001c00e800102023d3407284d7156e09ec3c18366803f102c011907e8033000401a8053054201040e3801b005e3fb493f9149003e1904931856924d9004e01a805305260014020863700020e9c01580190222006c01791490c82190c936928108664d140098028803300ac00283a701f2000400c803500a60a4c00382a1009215c413d83e7004101261498007000200d40298041022620f40ec83e705a500ae00283a701f2000401a80530526010431b80150056001c007831121a2050441e84728057005400283a7000200d402982930082006c015926d0c7e4a0441e8620808b3a840074015808218dc0669395034d002614980410c6e1c0c9a1806d0012005405e8105030203b2013c1590081008e0118879004d010600282b4801f003c07c81be80030e6c000403783420002019c22b000100a63368000804f0a3c0004021858e000200ec5810001006609e89aa8023043c000400d82120002005cbbf000305740828005001a00045c9800f062a))) (q (ReplayFast.packedGroup 3 0x1c2006c005031e0d6c1d481ed09aa0d7ca2680f50e0e03dc02980f9019e003402a803703bd003641e803108ba07c423b82251a56187c008800d06263e02005c0410c6e00f400b40078026063c1af80f90526001402080070cc202f401d815d25be009c007800b0135003e0098185001d0026009818f01ee03d401a805301f200140008009109a025c3a18801101200640c18025008e441200cc0410c6e006c016805a801303e4000801301ee00d4029883d001200c400c807501890026009800501f200040c784d501ea00d40298293008211840f28003003a0a84004801f18c2010c01c805a803f0a7c01984a901f5) (q (ReplayFast.packedGroup 2 0xed406840038376004c01a805301ea00243a3829302660004076801500b50006149801301ea00243a0816f000600d4029818f0f66208c07c8005008218dc01880d5007e001c000846118c242bc00f4009820a02f41498013000a002401a818f06b6001c1d481ed000613541af944d00a60474005800d065e) (ReplayFast.packedGroup 1 0x410c6e00d4029801301ea2c4c0c787b300121d1c411800307ba06ec099813f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40477 : (runProg 6 (evenMask 217) (s40477,get4 s40477 0) p40477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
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
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h44 h56 h64 h72 h80 h84 h103 h108 h120 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40477 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z2983 124),Z6836,(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4042 u72 72),Z7540,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1377,Z4926,Z1377,Z1377⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5670,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩⟩,⟨⟨(R u20 Z153 20),Z3318,Z7057,(R u20 Z153 20)⟩,⟨Z883,Z4230,Z7676,Z883⟩,⟨(R u93 Z1491 93),Z5067,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),Z6058,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3527,Z7218,(R (R Z350 u72 72) u103 103)⟩,⟨Z1108,Z4582,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5233,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z6358,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z507,Z3756,(R Z7418 u80 80),Z507⟩,⟨(R u20 Z1207 20),(R Z4802 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1867,Z5479,Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z6714,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R u124 Z3026 124) 127),(R Z6886 u80 80),(R u65 Z31 65)⟩,⟨Z714,Z4088,Z7572,Z714⟩,⟨Z1396,Z4968,Z1396,Z1396⟩,⟨Z2156,Z5720,Z2156,Z2156⟩⟩,⟨⟨(R u1 Z206 1),Z3355,Z7084,(R u1 Z206 1)⟩,⟨(R u20 Z941 20),Z4342,Z7724,(R u20 Z941 20)⟩,⟨(R u93 Z1527 93),Z5108,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z6130,Z2329,Z2329⟩⟩,⟨⟨Z367,Z3570,Z7285,Z367⟩,⟨Z1134,Z4667,Z1134,Z1134⟩,⟨Z1760,Z5259,Z1760,Z1760⟩,⟨Z2522,Z6418,Z2522,Z2522⟩⟩,⟨⟨Z537,Z3855,(R Z7442 u80 80),Z537⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4826 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1946,Z5526,Z1946,Z1946⟩,⟨(R Z2782 u120 120),Z6752,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3093 124),(R Z6940 u80 80),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),Z4132,Z7602,(R Z774 u80 80)⟩,⟨Z1419,Z4995,Z1419,Z1419⟩,⟨(R u44 Z2198 44),Z5796,(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z265,Z3417,Z7114,Z265⟩,⟨(R u20 Z993 20),Z4450,Z7809,(R u20 Z993 20)⟩,⟨(R u29 Z1565 29),Z5138,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6210,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3635,Z7321,(R u65 Z434 65)⟩,⟨Z1158,(R Z4741 u72 72),Z1158,Z1158⟩,⟨Z1818,Z5296,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z6498,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z562,(R Z3975 u72 72),Z7495,Z562⟩,⟨Z1321,(R Z4850 u72 72),Z1321,Z1321⟩,⟨Z1975,Z5575,Z1975,Z1975⟩,⟨(R u56 Z2847 56),(R Z6788 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3206 u125 125) u128 128),Z6977,(R u1 Z102 1)⟩,⟨Z792,Z4172,Z7644,Z792⟩,⟨(R Z1460 u84 84),Z5024,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u44 Z2246 44),Z5982,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨(R Z297 u72 72),Z3462,(R Z7190 u80 80),(R Z297 u72 72)⟩,⟨(R u20 Z1009 20),Z4520,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u64 Z1626 64),Z5178,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2421 109),(R Z6298 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z482,Z3682,Z7367,Z482⟩,⟨Z1186,(R Z4763 u72 72),Z1186,Z1186⟩,⟨(R u44 Z1835 44),Z5445,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2605 113),Z6586,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z579,(R Z4002 u72 72),Z7516,Z579⟩,⟨Z1349,(R Z4892 u72 72),Z1349,Z1349⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5618,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2927 113),Z6813,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z2987 124),Z6843,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4052,Z7544,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1383,Z4931,Z1383,Z1383⟩,⟨(R u45 Z2084 45),Z5687,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3323,(R Z7068 u80 80),(R u20 Z161 20)⟩,⟨Z900,Z4236,Z7689,Z900⟩,⟨(R (R u93 Z1499 93) u125 125),Z5089,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2312 45),Z6071,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z355,Z3533,Z7230,Z355⟩,⟨Z1117,Z4597,Z1117,Z1117⟩,⟨Z1734,Z5240,Z1734,Z1734⟩,⟨(R u113 Z2509 113),Z6370,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z511,Z3773,(R Z7425 u80 80),Z511⟩,⟨(R u56 Z1211 56),(R Z4807 u72 72),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨(R u56 Z2748 56),(R Z6733 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R u124 Z3032 124) 127),Z6904,(R u1 Z36 1)⟩,⟨(R Z721 u80 80),Z4098,Z7576,(R Z721 u80 80)⟩,⟨Z1406,Z4977,Z1406,Z1406⟩,⟨Z2182,Z5736,Z2182,Z2182⟩⟩,⟨⟨(R u65 Z227 65),Z3375,Z7089,(R u65 Z227 65)⟩,⟨Z954,Z4378,Z7739,Z954⟩,⟨(R u93 Z1531 93),Z5115,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6146,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z371,Z3577,(R Z7298 u80 80),Z371⟩,⟨Z1138,Z4686,Z1138,Z1138⟩,⟨Z1765,Z5266,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6438,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z543,Z3866,(R Z7448 u80 80),Z543⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4831 u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1951,Z5535,Z1951,Z1951⟩,⟨(R Z2786 u120 120),Z6761,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 (R Z3102 u108 108) 124),Z6948,(R u65 Z69 65)⟩,⟨Z780,Z4145,Z7620,Z780⟩,⟨(R u20 Z1427 20),Z5002,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2215,Z5805,Z2215,Z2215⟩⟩,⟨⟨Z270,Z3425,Z7137,Z270⟩,⟨(R u20 Z997 20),Z4469,Z7844,(R u20 Z997 20)⟩,⟨(R u93 Z1582 93),Z5143,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2365 109),Z6238,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z452 65),Z3642,Z7337,(R u65 Z452 65)⟩,⟨Z1170,(R Z4746 u72 72),Z1170,Z1170⟩,⟨Z1822,Z5419,Z1822,Z1822⟩,⟨Z2574,Z6514,Z2574,Z2574⟩⟩,⟨⟨Z566,(R Z3980 u72 72),Z7501,Z566⟩,⟨Z1328,(R Z4857 u72 72),Z1328,Z1328⟩,⟨(R u39 Z1987 39),Z5589,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6796,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3254 127),Z7003,(R u65 Z116 65)⟩,⟨Z796,Z4194,Z7650,Z796⟩,⟨(R u29 Z1473 29),Z5040,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2253 44),Z5998,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨Z303,Z3467,(R Z7199 u80 80),Z303⟩,⟨(R u29 Z1044 29),Z4530,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1653 u80 80),Z5213,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z6306 u80 80),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨Z488,Z3721,(R Z7399 u80 80),Z488⟩,⟨Z1192,(R Z4771 u72 72),Z1192,Z1192⟩,⟨Z1845,Z5454,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z6610,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4008 u72 72),Z7522,(R u44 Z584 44)⟩,⟨Z1354,Z4907,Z1354,Z1354⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5632,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u113 Z2939 113),Z6820,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2997,Z6851,(R u65 Z23 65)⟩,⟨Z682,Z4070,Z7557,Z682⟩,⟨Z1388,Z4955,Z1388,Z1388⟩,⟨(R u109 Z2122 109),Z5700,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3327,(R Z7074 u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z927,Z4314,Z7699,Z927⟩,⟨(R u29 Z1503 29),Z5095,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),Z6094,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z359,Z3540,Z7239,Z359⟩,⟨Z1122,Z4615,Z1122,Z1122⟩,⟨Z1749,Z5247,Z1749,Z1749⟩,⟨(R u113 Z2513 113),Z6386,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z519,Z3829,(R Z7430 u80 80),Z519⟩,⟨Z1215,(R Z4814 u72 72),Z1215,Z1215⟩,⟨(R u109 Z1906 109),Z5510,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6738,Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3037 127),(R Z6917 u80 80),(R u1 Z40 1)⟩,⟨Z745,Z4104,Z7582,Z745⟩,⟨Z1410,Z4982,Z1410,Z1410⟩,⟨(R Z2186 u108 108),Z5754,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z247,Z3392,Z7095,Z247⟩,⟨(R Z983 u84 84),Z4396,Z7763,(R Z983 u84 84)⟩,⟨(R u93 Z1535 93),Z5121,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6171,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z375,Z3595,(R Z7305 u80 80),Z375⟩,⟨Z1143,Z4704,Z1143,Z1143⟩,⟨Z1799,Z5272,Z1799,Z1799⟩,⟨(R u49 Z2531 49),Z6462,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z547,Z3875,(R Z7459 u80 80),Z547⟩,⟨(R u93 Z1286 93),(R Z4838 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1964,Z5545,Z1964,Z1964⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6773,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩⟩,⟨⟨⟨Z88,(R u45 (R u29 Z3124 29) 45),Z6955,Z88⟩,⟨Z784,Z4155,Z7633,Z784⟩,⟨(R u124 Z1443 124),Z5007,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2236 u108 108),Z5855,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z283,Z3434,Z7165,Z283⟩,⟨(R u20 Z1001 20),Z4494,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5155,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2386 45),Z6250,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z465,Z3649,Z7343,Z465⟩,⟨Z1175,(R Z4754 u72 72),Z1175,Z1175⟩,⟨(R u44 Z1826 44),Z5429,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2586 49),Z6538,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z570,(R Z3984 u72 72),Z7506,Z570⟩,⟨Z1335,(R Z4869 u72 72),Z1335,Z1335⟩,⟨(R u39 Z2000 39),Z5599,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6801,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7022,(R u65 Z126 65)⟩,⟨Z803,Z4211,Z7657,Z803⟩,⟨(R u29 Z1481 29),Z5058,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6018,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩⟩,⟨⟨(R u39 Z310 39),Z3500,Z7206,(R u39 Z310 39)⟩,⟨(R u93 Z1070 93),Z4536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5220,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6318 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z497,Z3729,(R Z7403 u80 80),Z497⟩,⟨Z1198,(R Z4775 u72 72),Z1198,Z1198⟩,⟨Z1851,Z5459,Z1851,Z1851⟩,⟨(R u56 (R u20 Z2647 20) 56),Z6662,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z594,(R Z4016 u72 72),Z7527,Z594⟩,⟨Z1358,Z4911,Z1358,Z1358⟩,⟨Z2045,Z5641,Z2045,Z2045⟩,⟨(R Z2967 u60 60),Z6826,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3022 u60 60) u63 63),Z6871,(R u65 Z27 65)⟩,⟨Z693,Z4082,Z7567,Z693⟩,⟨Z1392,Z4961,Z1392,Z1392⟩,⟨Z2146,Z5712,Z2146,Z2146⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3337,(R Z7079 u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z932 u84 84),Z4327,Z7707,(R Z932 u84 84)⟩,⟨(R u29 Z1507 29),Z5102,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z363,Z3564,Z7259,Z363⟩,⟨Z1128,Z4651,Z1128,Z1128⟩,⟨Z1754,Z5252,Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z6402,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z531,Z3848,(R Z7435 u80 80),Z531⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z4819 u72 72),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z1937,Z5519,Z1937,Z1937⟩,⟨Z2778,Z6748,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3044 127),(R Z6933 u80 80),(R u1 Z45 1)⟩,⟨Z750,Z4122,Z7592,Z750⟩,⟨Z1414,Z4989,Z1414,Z1414⟩,⟨(R u44 Z2191 44),Z5772,(R u44 Z2191 44),(R u44 Z2191 44)⟩⟩,⟨⟨Z258,Z3397,Z7107,Z258⟩,⟨Z988,Z4426,Z7788,Z988⟩,⟨(R u29 Z1554 29),Z5129,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6186,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z406,Z3617,Z7314,Z406⟩,⟨Z1147,(R Z4737 u72 72),Z1147,Z1147⟩,⟨(R Z1813 u103 103),Z5280,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2551 113),Z6478,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z557,Z3879,Z7489,Z557⟩,⟨Z1304,(R Z4843 u72 72),Z1304,Z1304⟩,⟨Z1971,Z5554,Z1971,Z1971⟩,⟨(R u56 Z2841 56),(R Z6781 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3170 64),Z6972,(R u1 Z92 1)⟩,⟨Z788,Z4164,Z7638,Z788⟩,⟨Z1451,Z5016,Z1451,Z1451⟩,⟨(R Z2240 u108 108),Z5966,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z293,Z3455,Z7178,Z293⟩,⟨(R u20 Z1005 20),Z4515,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1606,Z5163,Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z6274,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z475,Z3675,Z7350,Z475⟩,⟨Z1180,(R Z4758 u72 72),Z1180,Z1180⟩,⟨Z1830,Z5436,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z6562,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u44 Z575 44),(R Z3994 u72 72),Z7510,(R u44 Z575 44)⟩,⟨Z1344,(R Z4883 u72 72),Z1344,Z1344⟩,⟨Z2030,Z5606,Z2030,Z2030⟩,⟨Z2893,Z6808,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u64 (R u56 Z3279 56) 64),(R Z7053 u80 80),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4219,Z7664,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1486 93),Z5062,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6042 u80 80),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩⟩,⟨⟨Z343,Z3509,Z7211,Z343⟩,⟨(R u93 Z1083 93),Z4553,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5226,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z6338 u80 80),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z501,Z3735,(R Z7411 u80 80),Z501⟩,⟨Z1203,(R Z4782 u72 72),Z1203,Z1203⟩,⟨Z1860,Z5471,Z1860,Z1860⟩,⟨Z2681,Z6682,Z2681,Z2681⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4028 u72 72),Z7534,(R (R Z614 u80 80) u108 108)⟩,⟨Z1368,Z4916,Z1368,Z1368⟩,⟨(R u56 Z2050 56),Z5657,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2972 u60 60),Z6831,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z2984 124),Z6839,(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4043 u72 72),Z7541,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1380,Z4927,Z1380,Z1380⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5673,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩⟩,⟨⟨(R u20 Z158 20),Z3319,Z7060,(R u20 Z158 20)⟩,⟨(R u20 Z894 20),Z4231,Z7678,(R u20 Z894 20)⟩,⟨(R u93 Z1493 93),Z5068,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2303 45),Z6062,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3528,Z7224,(R (R Z351 u72 72) u103 103)⟩,⟨Z1111,Z4584,Z1111,Z1111⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z6362,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z508,Z3763,(R Z7420 u80 80),Z508⟩,⟨(R u56 (R u20 Z1208 20) 56),(R Z4803 u72 72),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R Z1868 u108 108),Z5488,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2720 113),(R Z6716 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3029 124),Z6887,(R u65 Z32 65)⟩,⟨(R Z718 u80 80),Z4094,Z7573,(R Z718 u80 80)⟩,⟨Z1400,Z4970,Z1400,Z1400⟩,⟨Z2161,Z5723,Z2161,Z2161⟩⟩,⟨⟨(R u1 Z207 1),Z3359,Z7085,(R u1 Z207 1)⟩,⟨(R u20 Z942 20),Z4350,Z7725,(R u20 Z942 20)⟩,⟨(R u93 Z1528 93),Z5109,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z6134,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z368,Z3572,(R Z7293 u80 80),Z368⟩,⟨Z1135,Z4668,Z1135,Z1135⟩,⟨Z1761,Z5261,Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z6426,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z539,Z3856,(R Z7444 u80 80),Z539⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4827 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1947,Z5527,Z1947,Z1947⟩,⟨(R Z2783 u120 120),Z6753,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z6941 u80 80),(R u65 Z66 65)⟩,⟨Z776,Z4134,Z7607,Z776⟩,⟨(R u20 Z1421 20),Z4996,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u44 Z2199 44),Z5797,(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨Z267,Z3420,Z7120,Z267⟩,⟨(R u20 Z994 20),Z4452,Z7810,(R u20 Z994 20)⟩,⟨(R u29 Z1567 29),Z5139,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6214,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3637,Z7332,(R u65 Z440 65)⟩,⟨Z1160,(R Z4742 u72 72),Z1160,Z1160⟩,⟨Z1819,Z5298,Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z6502,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z563,(R Z3976 u72 72),Z7496,Z563⟩,⟨Z1322,(R Z4852 u72 72),Z1322,Z1322⟩,⟨Z1976,Z5579,Z1976,Z1976⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6793,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3207 u125 125) u128 128),Z6979,(R u1 Z103 1)⟩,⟨Z793,Z4182,Z7646,Z793⟩,⟨(R u29 Z1468 29),Z5027,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2247 44),Z5986,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z298,Z3463,(R Z7191 u80 80),Z298⟩,⟨(R u20 Z1014 20),Z4526,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1627,Z5181,Z1627,Z1627⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6301 u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z483,Z3684,Z7390,Z483⟩,⟨Z1187,(R Z4766 u72 72),Z1187,Z1187⟩,⟨(R u44 Z1836 44),Z5447,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2612 113),Z6590,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4005 u72 72),Z7517,(R u44 Z580 44)⟩,⟨Z1350,(R Z4896 u72 72),Z1350,Z1350⟩,⟨(R u39 Z2037 39),Z5619,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2928 113),Z6815,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z2988 124),Z6845,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4054,Z7552,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1384,Z4932,Z1384,Z1384⟩,⟨(R u109 Z2110 109),Z5691,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z163,Z3324,(R Z7069 u80 80),Z163⟩,⟨Z901,Z4246,Z7692,Z901⟩,⟨Z1500,Z5090,Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z6078,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z356,Z3536,Z7232,Z356⟩,⟨Z1118,Z4599,Z1118,Z1118⟩,⟨Z1735,Z5241,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6371,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z512,Z3823,(R Z7426 u80 80),Z512⟩,⟨(R u20 Z1212 20),(R Z4808 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5497,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2749 56),Z6734,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3033 124),Z6907,(R u1 Z37 1)⟩,⟨Z722,Z4099,Z7578,Z722⟩,⟨Z1407,Z4979,Z1407,Z1407⟩,⟨(R Z2183 u108 108),Z5738,(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3376,Z7091,(R u65 Z232 65)⟩,⟨Z962,Z4379,Z7742,Z962⟩,⟨(R u93 Z1532 93),Z5116,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z6150,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z372,Z3589,(R Z7299 u80 80),Z372⟩,⟨Z1140,Z4687,Z1140,Z1140⟩,⟨(R u39 Z1770 39),Z5268,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2527 49),Z6450,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z544,Z3868,(R Z7450 u80 80),Z544⟩,⟨Z1254,(R Z4832 u72 72),Z1254,Z1254⟩,⟨Z1954,Z5536,Z1954,Z1954⟩,⟨Z2787,(R Z6764 u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6950,(R u65 Z70 65)⟩,⟨Z781,Z4146,Z7623,Z781⟩,⟨(R u20 Z1430 20),Z5003,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2231,Z5809,Z2231,Z2231⟩⟩,⟨⟨Z273,Z3427,Z7148,Z273⟩,⟨(R u20 Z998 20),Z4470,Z7846,(R u20 Z998 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5146,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2382,Z6241,Z2382,Z2382⟩⟩,⟨⟨Z455,Z3644,Z7338,Z455⟩,⟨Z1171,(R Z4749 u72 72),Z1171,Z1171⟩,⟨(R u44 Z1823 44),Z5420,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2575,Z6518,Z2575,Z2575⟩⟩,⟨⟨Z567,(R Z3981 u72 72),Z7502,Z567⟩,⟨Z1329,(R Z4862 u72 72),Z1329,Z1329⟩,⟨(R u39 Z1996 39),Z5593,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6797,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3255 127),Z7004,(R u65 Z117 65)⟩,⟨Z797,Z4199,Z7652,Z797⟩,⟨(R u29 Z1474 29),Z5042,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2255 44),Z6006,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨Z306,Z3471,Z7202,Z306⟩,⟨(R u29 Z1056 29),Z4531,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1654 u128 128),Z5215,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u44 Z2453 44),(R Z6310 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z489,Z3725,(R Z7400 u80 80),Z489⟩,⟨Z1193,(R Z4772 u72 72),Z1193,Z1193⟩,⟨Z1847,Z5455,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6614,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4013 u72 72),Z7523,(R u44 Z585 44)⟩,⟨Z1355,Z4908,Z1355,Z1355⟩,⟨(R u56 Z2042 56),Z5633,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2942 u125 125),Z6821,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2999,Z6853,(R u65 Z24 65)⟩,⟨Z683,Z4074,Z7558,Z683⟩,⟨Z1389,Z4956,Z1389,Z1389⟩,⟨Z2133,Z5708,Z2133,Z2133⟩⟩,⟨⟨(R Z189 u72 72),Z3328,(R Z7076 u80 80),(R Z189 u72 72)⟩,⟨Z928,Z4318,Z7700,Z928⟩,⟨(R u29 Z1504 29),Z5096,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z6102,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z360,Z3542,Z7242,Z360⟩,⟨Z1124,Z4616,Z1124,Z1124⟩,⟨Z1750,Z5248,Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z6390,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z522,Z3830,(R Z7431 u80 80),Z522⟩,⟨(R u56 Z1216 56),(R Z4815 u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1920 u103 103),Z5512,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6742,Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3038 127),Z6918,(R u1 Z41 1)⟩,⟨Z746,Z4114,Z7583,Z746⟩,⟨Z1411,Z4984,Z1411,Z1411⟩,⟨Z2187,Z5759,Z2187,Z2187⟩⟩,⟨⟨Z249,Z3393,Z7096,Z249⟩,⟨(R Z984 u84 84),Z4404,Z7770,(R Z984 u84 84)⟩,⟨(R u93 Z1536 93),Z5122,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),(R Z6174 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z377,Z3613,Z7308,Z377⟩,⟨Z1144,(R Z4733 u72 72),Z1144,Z1144⟩,⟨Z1800,Z5275,Z1800,Z1800⟩,⟨(R u49 Z2532 49),Z6463,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z548,Z3876,(R Z7462 u80 80),Z548⟩,⟨(R u93 Z1287 93),(R Z4839 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,Z5549,Z1966,Z1966⟩,⟨(R u127 Z2828 127),Z6774,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 (R u29 Z3125 29) 45),Z6959,(R u1 Z89 1)⟩,⟨Z785,Z4156,Z7634,Z785⟩,⟨Z1445,Z5010,Z1445,Z1445⟩,⟨(R Z2237 u108 108),Z5954,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z290,Z3451,(R Z7173 u80 80),Z290⟩,⟨(R u20 Z1002 20),Z4496,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u93 Z1593 93),Z5158,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6254,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z466,Z3651,Z7344,Z466⟩,⟨Z1177,(R Z4755 u72 72),Z1177,Z1177⟩,⟨(R u44 Z1827 44),Z5431,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2587 49),Z6546,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u44 Z572 44),(R Z3990 u72 72),Z7507,(R u44 Z572 44)⟩,⟨Z1336,(R Z4870 u72 72),Z1336,Z1336⟩,⟨(R u39 Z2001 39),Z5601,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2859 56),Z6803,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7029,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4212,Z7658,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1483 29),Z5059,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2264 44),Z6022,(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨(R u39 Z320 39),Z3501,Z7207,(R u39 Z320 39)⟩,⟨(R u93 Z1076 93),Z4546,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5223,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6326 u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z498,Z3730,(R Z7405 u80 80),Z498⟩,⟨Z1200,(R Z4777 u72 72),Z1200,Z1200⟩,⟨Z1854,Z5462,Z1854,Z1854⟩,⟨(R u124 Z2662 124),Z6666,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z599,(R Z4024 u72 72),Z7528,Z599⟩,⟨Z1359,Z4912,Z1359,Z1359⟩,⟨(R u56 Z2046 56),Z5645,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2968 u60 60),Z6827,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3023 u60 60),Z6875,(R u65 Z28 65)⟩,⟨Z694,Z4084,Z7568,Z694⟩,⟨Z1393,Z4964,Z1393,Z1393⟩,⟨(R u44 Z2150 44),Z5715,(R u44 Z2150 44),(R u44 Z2150 44)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3339,(R Z7080 u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z933 u84 84),Z4328,Z7709,(R Z933 u84 84)⟩,⟨(R u29 Z1508 29),Z5103,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),Z6118,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z364,Z3566,Z7260,Z364⟩,⟨Z1131,Z4652,Z1131,Z1131⟩,⟨Z1755,Z5253,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z6406,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z533,Z3850,(R Z7436 u80 80),Z533⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z4820 u72 72),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z1940,Z5521,Z1940,Z1940⟩,⟨Z2779,(R Z6749 u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3080 124),(R Z6934 u80 80),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),Z4123,Z7594,(R Z771 u80 80)⟩,⟨(R u20 Z1415 20),Z4991,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u44 Z2193 44),Z5774,(R u44 Z2193 44),(R u44 Z2193 44)⟩⟩,⟨⟨Z261,Z3399,Z7110,Z261⟩,⟨(R u20 Z990 20),Z4427,Z7789,(R u20 Z990 20)⟩,⟨(R u29 Z1555 29),Z5132,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6190,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3620,Z7315,(R u1 Z408 1)⟩,⟨Z1148,(R Z4738 u72 72),Z1148,Z1148⟩,⟨(R Z1814 u103 103),Z5283,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2552 113),Z6482,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z559,Z3881,Z7490,Z559⟩,⟨Z1307,(R Z4844 u72 72),Z1307,Z1307⟩,⟨Z1972,Z5557,Z1972,Z1972⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6782 u80 80),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3183,Z6973,(R u1 Z99 1)⟩,⟨Z789,Z4167,Z7640,Z789⟩,⟨(R u124 Z1452 124),Z5019,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2241,(R Z5970 u80 80),Z2241,Z2241⟩⟩,⟨⟨(R Z294 u72 72),Z3456,Z7183,(R Z294 u72 72)⟩,⟨(R u20 Z1006 20),Z4516,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1623,Z5172,Z1623,Z1623⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6278,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z476,Z3677,Z7351,Z476⟩,⟨Z1181,(R Z4759 u72 72),Z1181,Z1181⟩,⟨(R u44 Z1832 44),Z5437,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2602 113),Z6570,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z576,(R Z3996 u72 72),Z7512,Z576⟩,⟨Z1345,(R Z4884 u72 72),Z1345,Z1345⟩,⟨(R u39 Z2032 39),Z5608,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2895 49),Z6809,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z139,(R u64 Z3280 64),Z7054,Z139⟩,⟨(R u113 (R u65 Z872 65) 113),Z4220,Z7673,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1487 93),Z5063,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6046,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩⟩,⟨⟨(R Z347 u72 72),Z3510,Z7212,(R Z347 u72 72)⟩,⟨Z1091,Z4556,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5228,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6342 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z502,Z3738,(R Z7412 u80 80),Z502⟩,⟨Z1204,(R Z4799 u72 72),Z1204,Z1204⟩,⟨Z1863,Z5474,Z1863,Z1863⟩,⟨(R u49 Z2682 49),Z6690,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4030 u72 72),Z7535,(R Z615 u108 108)⟩,⟨Z1369,Z4919,Z1369,Z1369⟩,⟨Z2067,Z5658,Z2067,Z2067⟩,⟨(R u124 Z2973 124),Z6833,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z2985 124),Z6840,(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4044 u72 72),Z7542,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1381,Z4928,Z1381,Z1381⟩,⟨(R (R Z2082 u72 72) u120 120),Z5674,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩⟩,⟨⟨Z159,Z3320,Z7063,Z159⟩,⟨(R u20 Z895 20),Z4232,Z7680,(R u20 Z895 20)⟩,⟨(R u93 Z1494 93),Z5071,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2304 45),Z6066,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3530,Z7227,(R Z352 u103 103)⟩,⟨Z1114,Z4594,Z1114,Z1114⟩,⟨Z1712,Z5237,Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z6366,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z509,Z3765,(R Z7423 u80 80),Z509⟩,⟨Z1209,(R Z4804 u72 72),Z1209,Z1209⟩,⟨(R Z1869 u108 108),Z5489,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2731 u125 125),Z6719,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 (R u124 Z3030 124) 127),Z6896,(R u65 Z34 65)⟩,⟨(R Z719 u80 80),Z4095,Z7574,(R Z719 u80 80)⟩,⟨Z1402,Z4973,Z1402,Z1402⟩,⟨Z2171,Z5732,Z2171,Z2171⟩⟩,⟨⟨(R u65 Z221 65),Z3372,Z7086,(R u65 Z221 65)⟩,⟨(R u20 Z943 20),Z4352,Z7735,(R u20 Z943 20)⟩,⟨(R u93 Z1529 93),Z5110,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z6138,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z369,Z3574,(R Z7295 u80 80),Z369⟩,⟨Z1136,Z4676,Z1136,Z1136⟩,⟨Z1762,Z5262,Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z6430,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z541,Z3857,(R Z7445 u80 80),Z541⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4828 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1948,Z5530,Z1948,Z1948⟩,⟨(R Z2784 u120 120),Z6758,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u124 Z3100 124) u128 128),(R Z6942 u80 80),(R u65 Z67 65)⟩,⟨Z778,Z4136,Z7609,Z778⟩,⟨(R u20 Z1424 20),Z4997,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2204,Z5800,Z2204,Z2204⟩⟩,⟨⟨Z268,Z3422,Z7122,Z268⟩,⟨(R u20 Z995 20),Z4462,Z7833,(R u20 Z995 20)⟩,⟨(R u93 Z1580 93),Z5141,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6218,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3639,Z7334,(R u65 Z446 65)⟩,⟨Z1167,(R Z4744 u72 72),Z1167,Z1167⟩,⟨(R u44 Z1820 44),Z5301,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2557 113),Z6503,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z564,(R Z3978 u72 72),Z7497,Z564⟩,⟨Z1323,(R Z4853 u72 72),Z1323,Z1323⟩,⟨(R u39 Z1983 39),Z5587,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6794,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3208 u125 125) u128 128),Z6984,(R u1 Z104 1)⟩,⟨Z794,Z4183,Z7647,Z794⟩,⟨(R u29 Z1469 29),Z5036,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2249 44),Z5990,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R Z299 u72 72),Z3464,(R Z7192 u80 80),(R Z299 u72 72)⟩,⟨(R u20 Z1015 20),Z4527,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1637,Z5185,Z1637,Z1637⟩,⟨Z2435,(R Z6302 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z485,Z3688,Z7395,Z485⟩,⟨Z1190,(R Z4769 u72 72),Z1190,Z1190⟩,⟨Z1837,Z5449,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6594,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4006 u72 72),Z7518,(R u44 Z581 44)⟩,⟨Z1352,Z4904,Z1352,Z1352⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5620,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2933 113),Z6818,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2990,Z6848,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4056,Z7553,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1385,Z4935,Z1385,Z1385⟩,⟨(R u109 Z2115 109),Z5693,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨Z176,Z3325,(R Z7070 u80 80),Z176⟩,⟨Z908,Z4247,Z7694,Z908⟩,⟨(R u29 Z1501 29),Z5091,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6082,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z357,Z3538,Z7236,Z357⟩,⟨Z1119,Z4604,Z1119,Z1119⟩,⟨Z1736,Z5242,Z1736,Z1736⟩,⟨(R u113 Z2511 113),Z6378,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z513,Z3826,(R Z7428 u80 80),Z513⟩,⟨(R u20 Z1213 20),(R Z4811 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z1879 45),Z5501,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2750 56),Z6735,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3034 124),Z6909,(R u1 Z38 1)⟩,⟨Z724,Z4100,Z7579,Z724⟩,⟨Z1408,Z4980,Z1408,Z1408⟩,⟨(R Z2184 u108 108),Z5741,(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3382,Z7092,(R u65 Z233 65)⟩,⟨Z979,Z4386,Z7745,Z979⟩,⟨(R u93 Z1533 93),Z5118,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z6154,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z373,Z3591,(R Z7301 u80 80),Z373⟩,⟨Z1141,Z4688,Z1141,Z1141⟩,⟨(R u39 Z1782 39),Z5270,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2528 49),Z6454,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z545,Z3873,(R Z7453 u80 80),Z545⟩,⟨(R u29 Z1255 29),(R Z4833 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z5537,Z1962,Z1962⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6765,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6951,(R u65 Z71 65)⟩,⟨Z782,Z4147,Z7624,Z782⟩,⟨Z1440,Z5005,Z1440,Z1440⟩,⟨Z2232,Z5841,Z2232,Z2232⟩⟩,⟨⟨Z281,Z3430,Z7149,Z281⟩,⟨(R u20 Z999 20),Z4490,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1590 93),Z5148,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z6242,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z459,Z3645,Z7340,Z459⟩,⟨Z1172,(R Z4751 u72 72),Z1172,Z1172⟩,⟨Z1824,Z5422,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6526,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z568,(R Z3982 u72 72),Z7503,Z568⟩,⟨Z1330,(R Z4863 u72 72),Z1330,Z1330⟩,⟨(R u39 Z1998 39),Z5596,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6798,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7010,(R u65 Z118 65)⟩,⟨Z798,Z4206,Z7654,Z798⟩,⟨(R u29 Z1476 29),Z5045,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 Z2257 44),Z6010,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨Z308,Z3472,Z7203,Z308⟩,⟨(R u29 Z1057 29),Z4532,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5216,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 (R u44 Z2454 44) 64),(R Z6311 u80 80),(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩⟩,⟨⟨Z491,Z3726,(R Z7401 u80 80),Z491⟩,⟨Z1195,(R Z4773 u72 72),Z1195,Z1195⟩,⟨Z1848,Z5457,Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6654,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z586,(R Z4014 u72 72),Z7525,Z586⟩,⟨Z1356,Z4909,Z1356,Z1356⟩,⟨Z2043,Z5636,Z2043,Z2043⟩,⟨Z2946,Z6823,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3015,Z6857,(R u65 Z25 65)⟩,⟨Z684,Z4078,Z7559,Z684⟩,⟨Z1390,Z4957,Z1390,Z1390⟩,⟨Z2136,Z5710,Z2136,Z2136⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3333,(R Z7077 u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z930 u84 84),Z4322,Z7702,(R Z930 u84 84)⟩,⟨(R u29 Z1505 29),Z5097,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),Z6106,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z361,Z3543,Z7245,Z361⟩,⟨Z1125,Z4649,Z1125,Z1125⟩,⟨Z1751,Z5249,Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z6394,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z524,Z3843,(R Z7432 u80 80),Z524⟩,⟨(R u56 Z1217 56),(R Z4816 u72 72),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1924,Z5514,Z1924,Z1924⟩,⟨Z2770,Z6743,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3042 127),Z6920,(R u1 Z42 1)⟩,⟨Z747,Z4115,Z7585,Z747⟩,⟨Z1412,Z4985,Z1412,Z1412⟩,⟨(R Z2188 u108 108),Z5768,(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z255,Z3394,Z7099,Z255⟩,⟨(R Z985 u84 84),Z4414,Z7782,(R Z985 u84 84)⟩,⟨Z1552,Z5125,Z1552,Z1552⟩,⟨(R u45 Z2339 45),Z6178,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z378,Z3614,Z7311,Z378⟩,⟨Z1145,(R Z4734 u72 72),Z1145,Z1145⟩,⟨Z1811,Z5278,Z1811,Z1811⟩,⟨(R u113 Z2549 113),Z6470,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z551,Z3877,(R Z7463 u80 80),Z551⟩,⟨(R u93 Z1292 93),(R Z4840 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,Z5552,Z1967,Z1967⟩,⟨(R u127 Z2831 127),(R Z6779 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3158,Z6966,(R u1 Z90 1)⟩,⟨Z786,Z4162,Z7635,Z786⟩,⟨(R u124 Z1446 124),Z5014,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2238 u108 108),Z5958,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z291,Z3452,Z7176,Z291⟩,⟨(R u20 Z1003 20),Z4506,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5159,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2395 45),Z6258,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z471,Z3671,Z7348,Z471⟩,⟨Z1178,(R Z4756 u72 72),Z1178,Z1178⟩,⟨Z1828,Z5432,Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z6550,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z573,(R Z3991 u72 72),Z7508,Z573⟩,⟨Z1341,(R Z4871 u72 72),Z1341,Z1341⟩,⟨(R u39 Z2002 39),Z5602,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6806,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 (R Z3263 u125 125) 127),Z7037,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4214,Z7661,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),Z5060,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u44 Z2265 44) u60 60),Z6030,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩⟩,⟨⟨Z321,Z3503,Z7209,Z321⟩,⟨(R u93 Z1077 93),Z4547,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5224,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6330 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z499,Z3732,(R Z7406 u80 80),Z499⟩,⟨Z1201,(R Z4778 u72 72),Z1201,Z1201⟩,⟨Z1856,Z5464,Z1856,Z1856⟩,⟨(R u124 Z2668 124),Z6674,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z605,(R Z4025 u72 72),Z7531,Z605⟩,⟨Z1360,Z4914,Z1360,Z1360⟩,⟨(R u56 Z2047 56),Z5653,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2969 u60 60),Z6829,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3024 u60 60) u63 63),Z6876,(R u65 Z29 65)⟩,⟨Z695,Z4086,Z7569,Z695⟩,⟨Z1394,Z4966,Z1394,Z1394⟩,⟨(R u44 Z2151 44),Z5718,(R u44 Z2151 44),(R u44 Z2151 44)⟩⟩,⟨⟨Z194,Z3351,Z7082,Z194⟩,⟨Z934,Z4334,Z7718,Z934⟩,⟨(R u29 Z1509 29),Z5104,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z6122,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z365,Z3568,Z7261,Z365⟩,⟨Z1132,Z4656,Z1132,Z1132⟩,⟨Z1756,Z5256,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z6410,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z534,Z3852,(R Z7438 u80 80),Z534⟩,⟨(R u56 Z1221 56),(R Z4821 u72 72),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1943,Z5523,Z1943,Z1943⟩,⟨Z2780,Z6750,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3082 124),(R Z6935 u80 80),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),Z4124,Z7599,(R Z772 u80 80)⟩,⟨Z1416,Z4992,Z1416,Z1416⟩,⟨(R u44 Z2196 44),Z5777,(R u44 Z2196 44),(R u44 Z2196 44)⟩⟩,⟨⟨Z262,Z3401,Z7112,Z262⟩,⟨(R u20 Z991 20),Z4434,Z7791,(R u20 Z991 20)⟩,⟨(R u29 Z1556 29),Z5133,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z6198,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z421 1),Z3632,Z7316,(R u1 Z421 1)⟩,⟨Z1154,(R Z4739 u72 72),Z1154,Z1154⟩,⟨Z1815,Z5292,Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z6486,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z560,(R Z3973 u72 72),Z7492,Z560⟩,⟨Z1316,(R Z4847 u72 72),Z1316,Z1316⟩,⟨Z1973,Z5567,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6785 u80 80),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3201,Z6974,(R u1 Z100 1)⟩,⟨Z790,Z4168,Z7641,Z790⟩,⟨(R u124 Z1455 124),Z5022,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2243 44),Z5974,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨(R Z295 u72 72),Z3458,Z7185,(R Z295 u72 72)⟩,⟨(R u20 Z1007 20),Z4518,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u64 Z1624 64),Z5173,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2412 109),Z6282,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z478,Z3679,Z7353,Z478⟩,⟨Z1182,(R Z4761 u72 72),Z1182,Z1182⟩,⟨(R u44 Z1833 44),Z5438,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2603 113),Z6578,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z577,(R Z3998 u72 72),Z7513,Z577⟩,⟨Z1347,(R Z4887 u72 72),Z1347,Z1347⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5612,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u49 Z2901 49),Z6810,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨Z141,(R u64 (R u56 Z3284 56) 64),Z7055,Z141⟩,⟨(R u113 (R u65 Z875 65) 113),Z4226,Z7674,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1489 93),Z5064,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6050,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3512,Z7215,(R (R Z348 u72 72) u103 103)⟩,⟨Z1095,Z4566,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5229,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),Z6350,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z504,Z3739,(R Z7415 u80 80),Z504⟩,⟨(R u56 Z1205 56),(R Z4800 u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1865 u108 108),Z5475,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),Z6694,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4031 u72 72),Z7536,(R (R Z616 u80 80) u108 108)⟩,⟨Z1370,Z4923,Z1370,Z1370⟩,⟨(R (R Z2077 u103 103) u120 120),Z5661,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z2975 124),Z6834,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z2986 124),Z6842,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4050,Z7543,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1382,Z4930,Z1382,Z1382⟩,⟨Z2083,Z5678,Z2083,Z2083⟩⟩,⟨⟨(R u20 Z160 20),Z3321,Z7065,(R u20 Z160 20)⟩,⟨(R u20 Z897 20),Z4234,Z7688,(R u20 Z897 20)⟩,⟨(R u93 Z1496 93),Z5088,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2307 45),Z6070,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z354,Z3531,Z7229,Z354⟩,⟨Z1116,Z4595,Z1116,Z1116⟩,⟨Z1723,Z5238,Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z6369,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z510,Z3767,(R Z7424 u80 80),Z510⟩,⟨(R u56 Z1210 56),(R Z4806 u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1870 u108 108),Z5492,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,Z6726,Z2734,Z2734⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R u124 Z3031 124) 127),(R Z6902 u80 80),Z35⟩,⟨(R Z720 u80 80),Z4096,Z7575,(R Z720 u80 80)⟩,⟨Z1403,Z4974,Z1403,Z1403⟩,⟨Z2180,Z5733,Z2180,Z2180⟩⟩,⟨⟨(R u65 Z226 65),Z3373,Z7087,(R u65 Z226 65)⟩,⟨(R u20 Z944 20),Z4362,Z7738,(R u20 Z944 20)⟩,⟨(R u93 Z1530 93),Z5113,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z6139,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z370,Z3575,(R Z7296 u80 80),Z370⟩,⟨Z1137,Z4685,Z1137,Z1137⟩,⟨Z1763,Z5263,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6434,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z542,Z3861,(R Z7447 u80 80),Z542⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4829 u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1950,Z5533,Z1950,Z1950⟩,⟨Z2785,Z6759,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6947,(R u65 Z68 65)⟩,⟨Z779,Z4138,Z7618,Z779⟩,⟨Z1425,Z5000,Z1425,Z1425⟩,⟨Z2209,Z5802,Z2209,Z2209⟩⟩,⟨⟨Z269,Z3424,Z7123,Z269⟩,⟨(R u20 Z996 20),Z4464,Z7835,(R u20 Z996 20)⟩,⟨(R u93 Z1581 93),Z5142,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),(R Z6234 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3641,Z7335,(R u65 Z447 65)⟩,⟨Z1169,(R Z4745 u72 72),Z1169,Z1169⟩,⟨Z1821,Z5305,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6510,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z565,(R Z3979 u72 72),Z7498,Z565⟩,⟨Z1327,(R Z4854 u72 72),Z1327,Z1327⟩,⟨(R u39 Z1984 39),Z5588,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2850 56),Z6795,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3209 u125 125),Z6987,(R u65 Z115 65)⟩,⟨Z795,Z4184,Z7649,Z795⟩,⟨(R u29 Z1470 29),Z5037,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2251 44),Z5994,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨Z300,Z3465,(R Z7197 u80 80),Z300⟩,⟨Z1042,Z4528,Z1042,Z1042⟩,⟨Z1643,Z5212,Z1643,Z1643⟩,⟨(R u64 (R u44 Z2447 44) 64),(R Z6303 u80 80),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩⟩,⟨⟨Z486,Z3707,(R Z7398 u80 80),Z486⟩,⟨Z1191,(R Z4770 u72 72),Z1191,Z1191⟩,⟨(R u44 Z1838 44),Z5452,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2614 113),Z6606,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4007 u72 72),Z7519,(R u44 Z583 44)⟩,⟨Z1353,Z4906,Z1353,Z1353⟩,⟨(R u39 Z2039 39),Z5623,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2934 113),Z6819,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2991,Z6850,(R u65 Z22 65)⟩,⟨Z671,Z4062,Z7554,Z671⟩,⟨Z1386,Z4953,Z1386,Z1386⟩,⟨(R u109 Z2116 109),Z5696,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z182,Z3326,(R Z7071 u80 80),Z182⟩,⟨Z926,Z4248,Z7697,Z926⟩,⟨(R u29 Z1502 29),Z5093,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6086,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z358,Z3539,Z7238,Z358⟩,⟨Z1121,Z4614,Z1121,Z1121⟩,⟨Z1737,Z5245,Z1737,Z1737⟩,⟨(R u113 Z2512 113),Z6382,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z518,Z3827,(R Z7429 u80 80),Z518⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z4813 u72 72),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u109 Z1905 109),Z5509,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z6736,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3035 124),Z6912,(R u1 Z39 1)⟩,⟨Z729,Z4102,Z7580,Z729⟩,⟨Z1409,Z4981,Z1409,Z1409⟩,⟨(R Z2185 u108 108),Z5745,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨Z244,Z3385,Z7093,Z244⟩,⟨Z980,Z4388,Z7761,Z980⟩,⟨(R u93 Z1534 93),Z5120,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6162,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z374,Z3594,(R Z7302 u80 80),Z374⟩,⟨Z1142,Z4702,Z1142,Z1142⟩,⟨Z1789,Z5271,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6458,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z546,Z3874,(R Z7455 u80 80),Z546⟩,⟨(R u93 Z1281 93),(R Z4836 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨(R u56 Z2791 56),Z6767,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨Z87,(R u45 (R u29 Z3115 29) 45),Z6954,Z87⟩,⟨Z783,Z4148,Z7625,Z783⟩,⟨Z1442,Z5006,Z1442,Z1442⟩,⟨Z2235,Z5845,Z2235,Z2235⟩⟩,⟨⟨Z282,Z3433,Z7150,Z282⟩,⟨(R u20 Z1000 20),Z4492,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u93 Z1591 93),Z5152,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6246,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z460,Z3647,Z7341,Z460⟩,⟨Z1173,(R Z4753 u72 72),Z1173,Z1173⟩,⟨Z1825,Z5426,Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6534,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u44 Z569 44),(R Z3983 u72 72),Z7504,(R u44 Z569 44)⟩,⟨Z1332,(R Z4866 u72 72),Z1332,Z1332⟩,⟨(R u39 Z1999 39),Z5598,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6800,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7013,(R u65 Z125 65)⟩,⟨Z802,Z4210,Z7655,Z802⟩,⟨(R u29 Z1477 29),Z5049,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2260 44),Z6014,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨(R u39 Z309 39),Z3493,Z7204,(R u39 Z309 39)⟩,⟨Z1065,Z4534,Z1065,Z1065⟩,⟨(R (R Z1656 u80 80) u128 128),Z5217,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6314 u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z496,Z3727,(R Z7402 u80 80),Z496⟩,⟨Z1196,(R Z4774 u72 72),Z1196,Z1196⟩,⟨Z1850,Z5458,Z1850,Z1850⟩,⟨Z2628,Z6658,Z2628,Z2628⟩⟩,⟨⟨Z593,(R Z4015 u72 72),Z7526,Z593⟩,⟨Z1357,Z4910,Z1357,Z1357⟩,⟨(R u56 Z2044 56),Z5638,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2965,Z6824,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3020 u60 60) u63 63),Z6869,(R u65 Z26 65)⟩,⟨Z692,Z4080,Z7562,Z692⟩,⟨Z1391,Z4960,Z1391,Z1391⟩,⟨(R u44 Z2138 44),Z5711,(R u44 Z2138 44),(R u44 Z2138 44)⟩⟩,⟨⟨(R Z191 u84 84),Z3335,(R Z7078 u80 80),(R Z191 u84 84)⟩,⟨(R Z931 u84 84),Z4326,Z7703,(R Z931 u84 84)⟩,⟨(R u29 Z1506 29),Z5100,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),(R Z6110 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z362,Z3563,Z7248,Z362⟩,⟨Z1127,Z4650,Z1127,Z1127⟩,⟨Z1752,Z5251,Z1752,Z1752⟩,⟨(R u113 Z2516 113),Z6401,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z529,Z3847,(R Z7434 u80 80),Z529⟩,⟨(R u20 Z1218 20),(R Z4817 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1936,Z5516,Z1936,Z1936⟩,⟨Z2777,Z6744,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3043 127),(R Z6932 u80 80),(R u1 Z44 1)⟩,⟨Z748,Z4116,Z7588,Z748⟩,⟨Z1413,Z4986,Z1413,Z1413⟩,⟨Z2189,Z5769,Z2189,Z2189⟩⟩,⟨⟨Z256,Z3395,Z7101,Z256⟩,⟨(R Z986 u84 84),Z4422,Z7784,(R Z986 u84 84)⟩,⟨Z1553,Z5127,Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z379,Z3615,Z7312,Z379⟩,⟨Z1146,(R Z4736 u72 72),Z1146,Z1146⟩,⟨(R Z1812 u103 103),Z5279,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),Z6474,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z555,Z3878,(R Z7481 u80 80),Z555⟩,⟨(R u93 Z1293 93),(R Z4842 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z5553,Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6780 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3169 64),Z6971,(R u1 Z91 1)⟩,⟨Z787,Z4163,Z7637,Z787⟩,⟨(R u124 Z1449 124),Z5015,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2239 u108 108),Z5962,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z292,Z3454,Z7177,Z292⟩,⟨(R u20 Z1004 20),Z4508,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5160,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6270,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z472,Z3672,Z7349,Z472⟩,⟨Z1179,(R Z4757 u72 72),Z1179,Z1179⟩,⟨(R u44 Z1829 44),Z5434,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2590 49),Z6554,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u44 Z574 44),(R Z3992 u72 72),Z7509,(R u44 Z574 44)⟩,⟨Z1343,(R Z4874 u72 72),Z1343,Z1343⟩,⟨(R u39 Z2003 39),Z5603,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u56 Z2863 56),Z6807,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u64 (R u56 Z3278 56) 64),Z7039,(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4216,Z7662,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1485 93),Z5061,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6034,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩⟩,⟨⟨Z340,Z3505,Z7210,Z340⟩,⟨(R u93 Z1082 93),Z4548,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5225,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z6334 u80 80),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z500,Z3733,(R Z7407 u80 80),Z500⟩,⟨(R u20 Z1202 20),(R Z4779 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1857,Z5468,Z1857,Z1857⟩,⟨(R (R Z2677 u84 84) u120 120),Z6678,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4026 u72 72),Z7533,(R (R Z613 u80 80) u108 108)⟩,⟨Z1362,Z4915,Z1362,Z1362⟩,⟨(R u56 Z2049 56),Z5654,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2970 u60 60),Z6830,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3025 u63 63),Z6878,(R u65 Z30 65)⟩,⟨Z696,Z4087,Z7570,Z696⟩,⟨Z1395,Z4967,Z1395,Z1395⟩,⟨(R u44 Z2152 44),Z5719,(R u44 Z2152 44),(R u44 Z2152 44)⟩⟩,⟨⟨(R u1 Z195 1),Z3352,Z7083,(R u1 Z195 1)⟩,⟨Z936,Z4336,Z7723,Z936⟩,⟨(R u29 Z1510 29),Z5106,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6126,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z366,Z3569,Z7284,Z366⟩,⟨Z1133,Z4666,Z1133,Z1133⟩,⟨Z1759,Z5258,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z6414,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z536,Z3854,(R Z7439 u80 80),Z536⟩,⟨Z1229,(R Z4824 u72 72),Z1229,Z1229⟩,⟨Z1945,Z5525,Z1945,Z1945⟩,⟨(R Z2781 u120 120),Z6751,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3087 124),(R Z6938 u80 80),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),Z4130,Z7600,(R Z773 u80 80)⟩,⟨(R u20 Z1418 20),Z4993,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u44 Z2197 44),Z5781,(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z263,Z3413,Z7113,Z263⟩,⟨(R u20 Z992 20),Z4442,Z7794,(R u20 Z992 20)⟩,⟨(R u29 Z1564 29),Z5136,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6202,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z429,Z3633,Z7320,Z429⟩,⟨Z1155,(R Z4740 u72 72),Z1155,Z1155⟩,⟨(R Z1817 u103 103),Z5293,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),Z6494,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z561,(R Z3974 u72 72),Z7493,Z561⟩,⟨Z1317,(R Z4849 u72 72),Z1317,Z1317⟩,⟨Z1974,Z5570,Z1974,Z1974⟩,⟨(R u56 Z2846 56),(R Z6787 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3205 u125 125) u128 128),Z6976,(R u1 Z101 1)⟩,⟨Z791,Z4170,Z7643,Z791⟩,⟨(R u124 Z1458 124),Z5023,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u44 Z2244 44),Z5978,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨(R Z296 u72 72),Z3460,(R Z7188 u80 80),(R Z296 u72 72)⟩,⟨(R u20 Z1008 20),Z4519,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u64 Z1625 64),Z5176,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6294 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z481,Z3680,Z7360,Z481⟩,⟨Z1184,(R Z4762 u72 72),Z1184,Z1184⟩,⟨Z1834,Z5441,Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4001 u72 72),Z7514,(R u44 Z578 44)⟩,⟨Z1348,(R Z4889 u72 72),Z1348,Z1348⟩,⟨(R u39 Z2034 39),Z5615,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2921 113),Z6812,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3317,Z7056,(R u20 Z147 20)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4227,Z7675,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1490 93),Z5066,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6054,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3521,Z7216,(R (R Z349 u72 72) u103 103)⟩,⟨Z1107,Z4568,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5230,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),Z6354,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z506,Z3741,(R Z7417 u80 80),Z506⟩,⟨(R u20 Z1206 20),(R Z4801 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1866 u108 108),Z5476,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2714 113),Z6702,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4032 u72 72),Z7537,(R (R Z617 u80 80) u108 108)⟩,⟨Z1374,Z4924,Z1374,Z1374⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5666,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2976 124),Z6835,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40477 ok40477)
