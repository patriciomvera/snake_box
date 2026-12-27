import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s33197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 828752495148040224) (lf 57349)) (node (lf 88255274414894044026257412) (lf 7379472332187444281368) (lf 1044949469739286608) (lf 88255274414894044026257412)) (node (lf 864796144030826654) (lf 7527136372163099492404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990887) (lf 1130511270421233712) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3252619) (lf 1108019656671526944) (lf 13624254603)) (node (lf 130303739076749) (lf 94568469331996) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 8265060189303468556360) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 1130531063778312272) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235091) (lf 864780749256523806) (lf 8781442903887011250214) (lf 117108257235091)) (node (lf 64325255864341) (lf 105563719991326) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158341) (lf 1130512367651176462) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 8707745985290935238668) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416393367) (lf 13087801408) (lf 9076861030542101807152) (lf 12416393367)) (node (lf 12416639129) (lf 7379481350381815316524) (lf 12416639129) (lf 12416639129)) (node (lf 1728715) (lf 96767425511456) (lf 1728715) (lf 1728715)) (node (lf 3162391) (lf 1107966880112705556) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3440973) (lf 1107976775717404704) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 98966247473176) (lf 8781713156148537688168) (lf 88859811120685952352403462)) (node (lf 581699) (lf 9298113875234985246772) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130538758212337712) (lf 7852564517) (lf 7852564517))) (node (node (lf 11611119757) (lf 878288798956634136) (lf 8781442902787499622436) (lf 11611119757)) (node (lf 91276186993368266130636814) (lf 8265006121918684200988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 9298167931624653324364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909359) (lf 1130533264412213352) (lf 909359) (lf 909359))) (node (node (lf 7822230218758660702340) (lf 107215269134376) (lf 8560226090190170095654) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 900814488306286632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 738675560972320788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 882783596853854222) (lf 16577896681) (lf 16577896681))) (node (node (lf 85837127537679366701088780) (lf 1008922871206674499) (lf 8781587028970692018232) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 7896071249239915102252) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 138004547862560) (lf 8389369885) (lf 8389369885)) (node (lf 3211553) (lf 8781532965983954173972) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 1071957873766367264) (lf 13221601413)) (node (lf 57728185999397) (lf 7896125281440327368728) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 8265042165009354391606) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1130538758749208632) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879440525) (lf 1134996726496591896) (lf 8781532974780047196196) (lf 11879440525)) (node (lf 8781505959783715651726) (lf 9298167905236374257692) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449747527) (lf 747682759690207244) (lf 7449747527) (lf 7449747527)) (node (lf 7449747505) (lf 1130538762775740532) (lf 7449747505) (lf 7449747505))) (node (node (lf 87421443301511) (lf 900814494413422636) (lf 8781478938181588418608) (lf 87421443301511)) (node (lf 101717107859607) (lf 1008905279020367912) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 1062934734143586324) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852565098911132447113276) (lf 9002749776382260445198) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86441664369572064459407374) (lf 702645107438092312) (lf 8707800059272789360708) (lf 86441664369572064459407374)) (node (lf 4362575925) (lf 9298167914032467279916) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 936838890701586468) (lf 6376054815) (lf 6376054815)) (node (lf 3375405) (lf 738672808166719510) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 114355115524128) (lf 11208351879)) (node (lf 26941055082509) (lf 7379409283991684235292) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 7822338327135587500096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 936857584546742342) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 900809546141335580) (lf 1062939679261392932) (lf 12013707411)) (node (lf 11879702701) (lf 7084333437505344225310) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 1071941932861472780) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 8781388846397831544844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551422750854) (lf 1008905283517022260) (lf 936845485422542896) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 963880277192015912) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210304249880) (lf 1130512368188047382) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293443) (lf 1071934784022446094) (lf 3293443) (lf 3293443))) (node (node (lf 10625612834976808796184) (lf 7895918115857467949080) (lf 8560226107782356140102) (lf 10625612834976808796184)) (node (lf 12684992669) (lf 7527172397661583638574) (lf 12684992669) (lf 12684992669)) (node (lf 15101313244) (lf 1130512369261789222) (lf 15101313244) (lf 15101313244)) (node (lf 3424565) (lf 8781478923887937257494) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 90165859352608) (lf 548871)) (node (lf 1026919682631049378) (lf 8264916047727113371672) (lf 8707908152260916215888) (lf 1026919682631049378)) (node (lf 4362543153) (lf 9298023803242437673012) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 1130517867491098672) (lf 1925315) (lf 1925315))) (node (node (lf 24740957888523) (lf 3187075) (lf 7674593222366639472676) (lf 24740957888523)) (node (lf 8707709976289488486540) (lf 9297942725255005323292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249747652) (lf 8265096218100487585864) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639725) (lf 1130534362313244752) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86321931657349) (lf 918841536971112478) (lf 7305793449980110340134) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 7896125284738862252062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 137998239465486) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 8707754992490189996044) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 1008916278633300040) (lf 8560172056890246201400) (lf 253979)) (node (lf 12953526425) (lf 9297942734051098345516) (lf 12953526425) (lf 12953526425)) (node (lf 1663131) (lf 138001057775648) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 7305649324896429572116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 96762929217568) (lf 1409392645)) (node (lf 1035927981531652258) (lf 100065759117336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630403) (lf 9298167918430513791028) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1130512370469748792) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 878296495538143256) (lf 7305739405685070168100) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 7896107269240841109532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886871693) (lf 9298167936022699835476) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040935598) (lf 1130537662458789992) (lf 16040935598) (lf 16040935598))) (node (node (lf 17044108140563) (lf 112163272884264) (lf 1062940778773020710) (lf 17044108140563)) (node (lf 9002857884217955877012) (lf 1135001672419213352) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1130500273425743892) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510779624) (lf 1071934784021987342) (lf 16510779624) (lf 16510779624))) (node (node (lf 103914386137229) (lf 14228676692) (lf 1071957873766629432) (lf 103914386137229)) (node (lf 2056381) (lf 7527172396562072010796) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 138005219033120) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 1044916484390453268) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3293529) (lf 107758045659168) (lf 1105927)) (node (lf 3154485291) (lf 8265096191712208519192) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 116560447045686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1130517868833275972) (lf 7986798663) (lf 7986798663))) (node (node (lf 1450125) (lf 878288799225069596) (lf 8560181053094384680996) (lf 1450125)) (node (lf 26941189365801) (lf 783713199668396062) (lf 26941189365801) (lf 26941189365801)) (node (lf 5033746447) (lf 1130504670935449612) (lf 5033746447) (lf 5033746447)) (node (lf 893009) (lf 882782497342226444) (lf 893009) (lf 893009))) (node (node (lf 118207768879239) (lf 963877534184423468) (lf 882802289893998640) (lf 118207768879239)) (node (lf 105015642742935) (lf 918834384642424872) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 1130537656821645332) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548160517701820) (lf 7305703364793423233038) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 999903581552459918) (lf 7084252369413516525592) (lf 1062957271447437380) (lf 999903581552459918)) (node (lf 4094074909) (lf 7822230230848925761582) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1062939682415673380) (lf 14967038111) (lf 14967038111)) (node (lf 3506477) (lf 9076536757075279380502) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 1098992666072973344) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 86871887822876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 112163071557696) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 108859906261062) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 963859940924637212) (lf 8781695104366632828964) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8264952079822667284510) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 85221680873486) (lf 15101206733) (lf 15101206733)) (node (lf 13724936101522781667380) (lf 7305703363693911605260) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 48929945346069) (lf 13087703092) (lf 9002947953457562779696) (lf 48929945346069)) (node (lf 35737953542169) (lf 954875276826345512) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 137998776336406) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 675621310113693716) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 783709901133512728) (lf 1062958370959065158) (lf 303139)) (node (lf 4362592311) (lf 7896125293534955274286) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 137999850078246) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 891795195497594902) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1107975676205760544) (lf 1204357)) (node (lf 1368103) (lf 7379481339386699038744) (lf 1062977062656868440) (lf 1368103)) (node (lf 869299194305118384) (lf 8265042163909842763828) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1130531061630828592) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 8781397866791225835556) (lf 9887797121270128132100)) (node (lf 26941189349391) (lf 8264952078723155656732) (lf 26941189349391) (lf 26941189349391)) (node (lf 1053954476615417994) (lf 9298167929425630068808) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598604) (lf 127553751547992) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108257235077) (lf 10603749406) (lf 8707745999584586399782) (lf 117108257235077)) (node (lf 134702322573461) (lf 7896161313535881281566) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 1130533258372415502) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798700558169410289718) (lf 8781713105571002810380) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269899) (lf 954875276826345539) (lf 7674737348549831868472) (lf 1269899)) (node (lf 499755) (lf 8264952087519248678956) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 108862053597216) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 8707601874500905631764) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 1098975073886666784) (lf 4630683653)) (node (lf 26940786663461) (lf 7896071238244798824472) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 7527136373262611120182) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 138001058037816) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 900809545872900120) (lf 8707691955289546227748) (lf 11745222795)) (node (lf 131403519221903) (lf 8265060165114212745244) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 138552827412566) (lf 130305886822541) (lf 130305886822541)) (node (lf 909421) (lf 1099008061853302892) (lf 909421) (lf 909421))) (node (node (lf 47832447049751) (lf 117660831105064) (lf 9003074048749571244070) (lf 47832447049751)) (node (lf 65424767508519) (lf 918829986595848232) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 891797948303196180) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16510681272) (lf 6789140487533087719438) (lf 16510681272) (lf 16510681272))) (node (node (lf 990895282651873428) (lf 14362001475) (lf 9076861034940148318264) (lf 990895282651873428)) (node (lf 2056383) (lf 109962706092076) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 828752499644497956) (lf 16980353229) (lf 16980353229)) (node (lf 3326245) (lf 792716001010778134) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 1098986069003108384) (lf 2617434119)) (node (lf 11611234443) (lf 9298122867041077215256) (lf 11611234443) (lf 11611234443)) (node (lf 5839052807) (lf 123157516910646) (lf 5839052807) (lf 5839052807)) (node (lf 16577798375) (lf 1044942876092203076) (lf 16577798375) (lf 16577798375))) (node (node (lf 114361021612172) (lf 878296495806578716) (lf 9076689887159191650340) (lf 114361021612172)) (node (lf 3288719401) (lf 1008893184392364062) (lf 3288719401) (lf 3288719401)) (node (lf 12322920488879407054862) (lf 1130512367516958732) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 860209) (lf 1107962482066194444) (lf 860209) (lf 860209))) (node (node (lf 100615985488007) (lf 11543273516) (lf 9002893910262034235440) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 900825483422728232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 747682760361295894) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389402689) (lf 8560117990604973473806) (lf 8389402689) (lf 8389402689))) (node (node (lf 53328528793629) (lf 8264843990133075312664) (lf 8707908145663846449220) (lf 53328528793629)) (node (lf 8389107741) (lf 7896026214343152943150) (lf 8389107741) (lf 8389107741)) (node (lf 6510321697) (lf 1107975678689460260) (lf 6510321697) (lf 6510321697)) (node (lf 3440943) (lf 8560081966206000955414) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253509) (lf 3244397) (lf 130849266401312) (lf 1253509)) (node (lf 130304007577771) (lf 900805692213231644) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852101) (lf 116561118134336) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 1062958374113345606) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 1134996726765027356) (lf 9076870031144286797860) (lf 29139004497941)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 747682759824424974) (lf 14430150867) (lf 14430150867)) (node (lf 16443662517) (lf 7674674273965792755724) (lf 16443662517) (lf 16443662517))) (node (node (lf 31338296188949) (lf 13087719478) (lf 1098975073886994480) (lf 31338296188949)) (node (lf 11511025036863824265240) (lf 1008922871206674472) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810643) (lf 1130533258909286422) (lf 1810643) (lf 1810643)) (node (lf 3260685) (lf 747678904554356756) (lf 3260685) (lf 3260685))) (node (node (lf 1400995) (lf 954846689523728408) (lf 8781695123058330501190) (lf 1400995)) (node (lf 4228309023) (lf 9298113871936450363438) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 1130533259983028262) (lf 942187) (lf 942187)) (node (lf 3309881) (lf 1071939182068957206) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 91265370996768) (lf 1204359)) (node (lf 30239321546759) (lf 95667712540696) (lf 1071986461069115480) (lf 30239321546759)) (node (lf 106115624272048) (lf 9298077846437966217268) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258149) (lf 1071953476592713776) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093899) (lf 109962102112323) (lf 7674638258362913259556) (lf 112710479093899)) (node (lf 61026184060943) (lf 7379562406379015110684) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 9298113888429124780108) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 130850138996824) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136348821) (lf 95668450738216) (lf 8560181054193896308774) (lf 117110136348821)) (node (lf 134702591025317) (lf 138549069316126) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364932) (lf 1130538755930636302) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 8781325797102559870990) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129505521677) (lf 1008918479804039244) (lf 8781541992974418231352) (lf 51129505521677)) (node (lf 417835) (lf 100067101294636) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 10402594848) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 8560117993903508357140) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1351813) (lf 3473749) (lf 936849882931986464) (lf 1351813)) (node (lf 57727649128487) (lf 7822320290746845429784) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 9298023804341949300790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1130533261190987832) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 954870333587488792) (lf 7674728330355460833316) (lf 96217938911371)) (node (lf 131403384938639) (lf 8265096193911231774748) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 1130484879725854732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 1108015258960576620) (lf 7449944145) (lf 7449944145))) (node (node (lf 84023517546408279848181766) (lf 1335336) (lf 7674674293757002055728) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 864790088797028392) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 85222083985428) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 738668410120208398) (lf 2056435) (lf 2056435))) (node (node (lf 18144022421519) (lf 16912769148) (lf 8707755023276515573828) (lf 18144022421519)) (node (lf 1400987) (lf 8265096202707324796972) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 891802894427799588) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 1107967979624333334) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1044943972181000224) (lf 1237127)) (node (lf 15771984011) (lf 711654505716105244) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789314) (lf 7896107289032050409536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 1071964473856475204) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570207763) (lf 819744752848519196) (lf 8781587017975575740452) (lf 5570207763)) (node (lf 4362477613) (lf 7527046288075924013086) (lf 4362477613) (lf 4362477613)) (node (lf 663629) (lf 137998105247756) (lf 663629) (lf 663629)) (node (lf 7852679251) (lf 7674584201973245181964) (lf 7852679251) (lf 7852679251))) (node (node (lf 7895918115861830975622) (lf 11678277678) (lf 8707755012281399296048) (lf 7895918115861830975622)) (node (lf 1515577) (lf 1008911876090232872) (lf 1515577) (lf 1515577)) (node (lf 53332287234073) (lf 1130504671606538262) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 8781532962685419290638) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732825) (lf 6420178589958019465240) (lf 9076861041537218084932) (lf 35736342732825)) (node (lf 16980123837) (lf 7822284274044454305838) (lf 16980123837) (lf 16980123837)) (node (lf 6510223393) (lf 1130504672680280102) (lf 6510223393) (lf 6510223393)) (node (lf 3211569) (lf 9076590800270807924758) (lf 3211569) (lf 3211569)))) (node (node (node (lf 109961364422788) (lf 3277173) (lf 1108013059601661984) (lf 109961364422788)) (node (lf 130304007577765) (lf 10469310492) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 123158187999296) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 1107994370387132486) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980732527781374738436) (lf 89620801191966) (lf 7674638259462424887334) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 7822284265248361283614) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 828747553117241358) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 7305793435686459179020) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428900450345598996) (lf 963877535526600768) (lf 9003056039848619868208) (lf 10330428900450345598996)) (node (lf 101717107974297) (lf 14362001448) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 1107970730551590934) (lf 1827027) (lf 1827027)) (node (lf 3260687) (lf 936830091722489876) (lf 3260687) (lf 3260687))) (node (node (lf 24741763391493) (lf 6420241640352802766872) (lf 9003074066341757288518) (lf 24741763391493)) (node (lf 12953575583) (lf 138550143057966) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 828759098861748272) (lf 1990885) (lf 1990885)) (node (lf 3473723) (lf 9003074039953478221846) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 882795691481792544) (lf 90117)) (node (lf 125906229502117) (lf 7527046284777389129752) (lf 1062963868517204048) (lf 125906229502117)) (node (lf 1581121) (lf 7822284277342989189172) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 891809493645049904) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3309943) (lf 6494001601647080685604) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 7084333436405832597532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399365) (lf 9298077857433082495048) (lf 14027399365) (lf 14027399365)) (node (lf 68726792233005) (lf 1062963871671484496) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626131) (lf 878307491057238046) (lf 8560118003799113007142) (lf 99516339626131)) (node (lf 64324987297813) (lf 7896107270340352737310) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 936833944174329870) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 8781532961585907662860) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416393365) (lf 918844288233209928) (lf 7305793459875714990136) (lf 12416393365)) (node (lf 106115288703129) (lf 7527055302971760164908) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 96765278027808) (lf 2056403) (lf 2056403)) (node (lf 3277079) (lf 6125057704176870785044) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3457357) (lf 828759092217905184) (lf 1597587)) (node (lf 100617059360903) (lf 7379517368183718068248) (lf 9076861061328427384936) (lf 100617059360903)) (node (lf 614467) (lf 116560312827956) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 882806692436803640) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758603405) (lf 89620398538776) (lf 9002803831672416895012) (lf 13758603405)) (node (lf 91277957943850287122169894) (lf 9298023790048298139676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 123158993305676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040935654) (lf 1071984265065775208) (lf 16040935654) (lf 16040935654))) (node (node (lf 7822230220957683957892) (lf 109962102112296) (lf 8707800042780114944038) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 918828887084204072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653250196) (lf 747682760227078164) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896633) (lf 891790796242812942) (lf 16577896633) (lf 16577896633))) (node (node (lf 85837127663781805736280084) (lf 1008922877850550356) (lf 9002947957855609290808) (lf 85837127663781805736280084)) (node (lf 1548467) (lf 8265006130714777223212) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 130852286480416) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 891794095985967124) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 1107986671322202144) (lf 11074183301)) (node (lf 57728186064937) (lf 8265060162915189489688) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172896167502018) (lf 109963377180726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 891820488761327684) (lf 7986864231) (lf 7986864231))) (node (node (lf 1450127) (lf 10939990040) (lf 9002893903664964468772) (lf 1450127)) (node (lf 8781505959783715618958) (lf 123155772080156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436399631) (lf 1130494775330652172) (lf 5436399631) (lf 5436399631)) (node (lf 893033) (lf 6051171644292049518604) (lf 893033) (lf 893033))) (node (node (lf 100615985504407) (lf 918828892922937388) (lf 9002839867066505691184) (lf 100615985504407)) (node (lf 135802102669479) (lf 1135006070465789992) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 1130533258775068692) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1139548161054703836) (lf 9076536752677232869390) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 855771350710796430) (lf 6346382606463792283672) (lf 8781587035567761784900) (lf 855771350710796430)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 1130517866685792292) (lf 778271) (lf 778271)) (node (lf 3391789) (lf 8560027923010472411158) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 1044949469739221024) (lf 13355835527)) (node (lf 59926672416805) (lf 7526983236581629083676) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 7896125303430559924288) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1130517868967493702) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 918841536836894748) (lf 1071946878650351652) (lf 14161191059)) (node (lf 12953460911) (lf 8264925058224903012382) (lf 12953460911) (lf 12953460911)) (node (lf 6510223437) (lf 1130534357749841932) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 7674593209172499939340) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1135006073083625524) (lf 8560226095687728234544) (lf 1253401)) (node (lf 35737953558553) (lf 1008916274136809512) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 936833944711200790) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 8707908115977032499214) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884652056) (lf 8264852997332330070040) (lf 8707800060372300988486) (lf 10625756950164884652056)) (node (lf 16980091053) (lf 8265042160611307880494) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095056) (lf 936839992360697894) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473717) (lf 882787996242837526) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 1044925280483049504) (lf 155659)) (node (lf 1026915284114751620) (lf 9297933715856727310360) (lf 8781695128555888640080) (lf 1026915284114751620)) (node (lf 4362543137) (lf 105565196386356) (lf 4362543137) (lf 4362543137)) (node (lf 1925283) (lf 96767425839152) (lf 1925283) (lf 1925283))) (node (node (lf 42334217805837) (lf 3219847) (lf 747687704002871332) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 95667980976156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 116561655005256) (lf 630859) (lf 630859)) (node (lf 139104127590605) (lf 1098992668690514000) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339658901) (lf 963877533244899358) (lf 7674728331454972461094) (lf 99516339658901)) (node (lf 93091568025198314593222676) (lf 8265060166213724373022) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632900) (lf 1044920335231418382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 65428660084791) (lf 936825694213242892) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286299) (lf 1008916280780783688) (lf 8707746009480191049784) (lf 1286299)) (node (lf 864792845495992472) (lf 95669054717996) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956932425629850) (lf 107762541953056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 7674584206371291693076) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 1044931877552914464) (lf 2483134469)) (node (lf 1035923583015338118) (lf 7379562404179991855128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663171) (lf 123157382692916) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 936849887965347896) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154370575) (lf 810737553325326360) (lf 7674674287159932289060) (lf 3154370575)) (node (lf 97318524510351) (lf 8265042150715703230492) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 123159530176596) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902830) (lf 1130538761970434152) (lf 16040902830) (lf 16040902830))) (node (node (lf 30238650343447) (lf 116559171977256) (lf 1071947978161979430) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 11543085096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1130504671472320532) (lf 65426915254295) (lf 65426915254295)) (node (lf 135256306679992) (lf 1107963581577822222) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 121506572181645) (lf 1008923975214694486) (lf 1098979471933505592) (lf 121506572181645)) (node (lf 1564851) (lf 7896107278036934131756) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 747687708499165220) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 1071938082557329428) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3342681) (lf 1044942872669356064) (lf 1543626759)) (node (lf 3154468875) (lf 9298113859841822457880) (lf 3154468875) (lf 3154468875)) (node (lf 8412670172895966150788) (lf 8265105215404137693238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798631) (lf 107762542116932) (lf 7986798631) (lf 7986798631))) (node (node (lf 1712269) (lf 89620666974236) (lf 8707755005684329529380) (lf 1712269)) (node (lf 35737416622125) (lf 864777994169024542) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449665551) (lf 882790748511567884) (lf 7449665551) (lf 7449665551)) (node (lf 892977) (lf 891789696731185164) (lf 892977) (lf 892977))) (node (node (lf 118209782161559) (lf 1008900885470511148) (lf 8560172052492199690288) (lf 118209782161559)) (node (lf 135801968320663) (lf 954863182198259752) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 1130538756333289492) (lf 48934106603545) (lf 48934106603545)) (node (lf 9335178535360133824700) (lf 792711605648752654) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140077751713934) (lf 7379400274593406222360) (lf 1071964470836396100) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 8264952088618760306734) (lf 8389107765) (lf 8389107765)) (node (lf 123160269340830) (lf 1062939680268189732) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522861) (lf 6494001593950499291158) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253511) (lf 3260777) (lf 1107999865461932064) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 774704900767809564) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933703852103) (lf 7896161332227578953792) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257865) (lf 138001997561926) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 963877533110681628) (lf 8781713118765142343716) (lf 1220629)) (node (lf 3691421747) (lf 98966650126366) (lf 3691421747) (lf 3691421747)) (node (lf 15101206729) (lf 137998239006734) (lf 15101206729) (lf 15101206729)) (node (lf 13724904574675183108148) (lf 792710506137124876) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31338296188951) (lf 864791194952532022) (lf 1044931877553242160) (lf 31338296188951)) (node (lf 31339638497305) (lf 1135019264605519912) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007691) (lf 1044920335768289302) (lf 1007691) (lf 1007691)) (node (lf 3178765) (lf 675621313871790100) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 864774695634141208) (lf 1071965570348023878) (lf 319523)) (node (lf 4362592303) (lf 8265060175009817395246) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181)) (node (lf 3178809) (lf 8560181045397803286550) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 792724797103849504) (lf 1335429)) (node (lf 30239724216359) (lf 7527055291976643887128) (lf 1071984262045827160) (lf 30239724216359)) (node (lf 869299194305118384) (lf 9298059832039456702516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 1062946279485440048) (lf 7315726437) (lf 7315726437))) (node (node (lf 10537246859) (lf 3539325) (lf 6789194542823244169252) (lf 10537246859)) (node (lf 26941189316623) (lf 98966515908636) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 123158724870216) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598572) (lf 138004279394392) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136316053) (lf 13087522846) (lf 8781532975879558823974) (lf 117110136316053)) (node (lf 103916265447589) (lf 116558836432926) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 1071941932995690510) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684411688424226870) (lf 9076861010750892507148) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 1286173) (lf 954875284275494988) (lf 891813887195267128) (lf 1286173)) (node (lf 1007677) (lf 98967589650476) (lf 1007677) (lf 1007677)) (node (lf 8389402717) (lf 138001997414432) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 8781388850795878055956) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 1107982273275625504) (lf 4630814725)) (node (lf 31338833174565) (lf 8265006119719660945432) (lf 31338833174565) (lf 31338833174565)) (node (lf 55531042086981) (lf 7822284278442500816950) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 1044936279022436408) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 900803493190197272) (lf 8781478931584518651940) (lf 10671480967)) (node (lf 131403384971431) (lf 9298077833243826683932) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 138553498501216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976913) (lf 1130537662727225452) (lf 7449976913) (lf 7449976913))) (node (node (lf 84022336846697872777953286) (lf 123156241842216) (lf 9076861025044543668262) (lf 84022336846697872777953286)) (node (lf 65424767508503) (lf 963865983540641832) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 1130512368053829652) (lf 135804116164807) (lf 135804116164807)) (node (lf 16376463544) (lf 7231862345302922264590) (lf 16376463544) (lf 16376463544))) (node (node (lf 990895282651873420) (lf 15033720928) (lf 7674737355146901635140) (lf 990895282651873420)) (node (lf 1466539) (lf 7822338316140471222316) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 882795697320525860) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 828744798566613014) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 1107993268392067104) (lf 4764917767)) (node (lf 15772000427) (lf 117657945423896) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 138550679928886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1130531062973005892) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 783715955829489692) (lf 936838888352776228) (lf 1204243)) (node (lf 4362477615) (lf 10603528222) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 936833944040112140) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 6125057699778824273932) (lf 7047094321) (lf 7047094321))) (node (node (lf 118208171532423) (lf 900815593925050414) (lf 7674737344151785357360) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 918839882200645672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 1130494776001740822) (lf 53332287332425) (lf 53332287332425)) (node (lf 794689) (lf 7305793436785970806798) (lf 794689) (lf 794689))) (node (node (lf 35736342749209) (lf 85772107743256) (lf 8781695121958818873412) (lf 35736342749209)) (node (lf 12953559221) (lf 8264961095818015064110) (lf 12953559221) (lf 12953559221)) (node (lf 6510288977) (lf 792724804284579878) (lf 6510288977) (lf 6510288977)) (node (lf 3457327) (lf 8707655918795945803798) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646725) (lf 3285391) (lf 135247849783328) (lf 1646725)) (node (lf 130303739125925) (lf 918820090991149084) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 9298122889031309770816) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 1130533262130511942) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 10940022812) (lf 6789194543922755797030) (lf 46731190542357)) (node (lf 12282388627) (lf 100066161770526) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 1130494775464869902) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 828739303156154380) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48930482233365) (lf 900825489529700416) (lf 1107982273275953200) (lf 48930482233365)) (node (lf 11511056563710617518104) (lf 1135023662652096552) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810635) (lf 1071941933532561430) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 792714901499150356) (lf 3293453) (lf 3293453))) (node (node (lf 1466531) (lf 963853888912687128) (lf 9003056051943247773766) (lf 1466531)) (node (lf 4228243487) (lf 116559910174766) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 8707908120375079010326) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1044926379994693664) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 7084360455804573614104) (lf 1099008059235991640) (lf 88859811120685952419553314)) (node (lf 106115490054320) (lf 112162266251316) (lf 106115490054320) (lf 106115490054320)) (node (lf 7315693637) (lf 1130534360165761072) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537246853) (lf 734172511369134104) (lf 792723700276658212) (lf 10537246853)) (node (lf 25841409253391) (lf 7527136358968959959068) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 116561923440716) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413527748780) (lf 138004682096728) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6641530511650192507012) (lf 107214061027368) (lf 8781541983078813581350) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 783720896249823272) (lf 134702591025301) (lf 134702591025301)) (node (lf 990909030104334484) (lf 698140415546802196) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 738668406630514702) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 13690830915) (lf 9002902921859335503928) (lf 33537050976269)) (node (lf 1007667) (lf 7379562415175108132908) (lf 1007667) (lf 1007667)) (node (lf 6241820701) (lf 127553751547936) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 7305793440084505690132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1613957) (lf 3539285) (lf 101160975794208) (lf 1613957)) (node (lf 57728185999399) (lf 7896107267041817853976) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 105565330604086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1071957876786708536) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 963859940656201752) (lf 882795692824231972) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 9298113862040845713436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 1130485979237498892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944113) (lf 1130538762238869612) (lf 7449944113) (lf 7449944113))) (node (node (lf 87421443301523) (lf 783720904101576748) (lf 828759094365454384) (lf 87421443301523)) (node (lf 101717107957911) (lf 900818886352863272) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 137998642118676) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 8560027918612425900046) (lf 2056427) (lf 2056427))) (node (node (lf 86441664234464075638292494) (lf 16912449603) (lf 8781541999571487998020) (lf 86441664234464075638292494)) (node (lf 2056363) (lf 9298113870836938735660) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 1130512369127571492) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 6493992586751244533782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3408225) (lf 1062958370958917664) (lf 1368199)) (node (lf 8633859947400709554314) (lf 6346391615862070296604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 8265042170506912530496) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422740499) (lf 864776894657355804) (lf 9002947946860493013028) (lf 3422740499)) (node (lf 4362477609) (lf 7895981169550786134046) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 1044920335097200652) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 738667310608580620) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900690) (lf 11677491246) (lf 8781541988576371720240) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 12885426216) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 882790749182656534) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3219847) (lf 891790797451083790) (lf 3219847) (lf 3219847))) (node (node (lf 53328528777241) (lf 6641539518842936737816) (lf 9003083072441500418116) (lf 53328528777241)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 106389051217826615441096736) (lf 882796796832153638) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3244337) (lf 7674674279463350894614) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006739467) (lf 3309941) (lf 1071986461069115424) (lf 1006739467)) (node (lf 130304007577741) (lf 7084324429206577840156) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 138551351017536) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 114359611883600) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 107212987236382) (lf 792724799788285990) (lf 83418980840614172431630340)) (node (lf 64324987412517) (lf 7896071241543333707806) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 882790748645785614) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 7674728317161321299980) (lf 16443547861) (lf 16443547861))) (node (node (lf 84628054252200188107210772) (lf 1008913531800387648) (lf 9076843016143592292400) (lf 84628054252200188107210772)) (node (lf 12416639157) (lf 15033172008) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 90170355646496) (lf 1827019) (lf 1827019)) (node (lf 3178773) (lf 81369766297620) (lf 3178773) (lf 3178773))) (node (node (lf 88253503491431971867082756) (lf 6641602569237720039448) (lf 9076861042636729712710) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 828759096714264624) (lf 1876163) (lf 1876163)) (node (lf 3506491) (lf 9076861016248450646038) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 891802890870751264) (lf 155653)) (node (lf 125905692565637) (lf 7822194189957278826520) (lf 1071971067906162768) (lf 125905692565637)) (node (lf 4362592289) (lf 7896071253637961613364) (lf 4362592289) (lf 4362592289)) (node (lf 1892515) (lf 1130512369932877872) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3342711) (lf 6789149506826970382372) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 7822203199355556839452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012101) (lf 112163608428616) (lf 15638012101) (lf 15638012101)) (node (lf 110016824868412175078228012) (lf 1130533262801600592) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108525670547) (lf 900809546275553310) (lf 8707691956389057855526) (lf 117108525670547)) (node (lf 93089501971846011145191444) (lf 8265042151815214858270) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 1130517865209397262) (lf 48933972254741) (lf 48933972254741)) (node (lf 134705544077493) (lf 891789697939456012) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101165338640532) (lf 963880282359513160) (lf 7674728341350577111096) (lf 101165338640532)) (node (lf 12953526453) (lf 7822203208151649861676) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 138000520839200) (lf 1728667) (lf 1728667)) (node (lf 3326231) (lf 6493992585651732906004) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 882802288551657504) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 7896026202248525037592) (lf 9076870070726705397868) (lf 127005875364007)) (node (lf 680003) (lf 8265105214304626065460) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1130511270958104632) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758734477) (lf 107212584583192) (lf 9076590807967389319204) (lf 13758734477)) (node (lf 91277957880799342247591950) (lf 105563585773596) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947084) (lf 138552156323916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 1130534363923857512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957885309060) (lf 109955995164712) (lf 8781587019075087368230) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 954857684640038952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1130494775867523092) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 936826793187606542) (lf 16577798329) (lf 16577798329))) (node (node (lf 85837127663781805736280076) (lf 14228414548) (lf 1044936275599753272) (lf 85837127663781805736280076)) (node (lf 1548459) (lf 9298023798844391161900) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 138004682096672) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 8560181044298291658772) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 891820483057057824) (lf 13221666949)) (node (lf 10920724719606218145828) (lf 112160387203096) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7822338331541218279556) (lf 8265060179407863906358) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 1130512371275055172) (lf 7449927751) (lf 7449927751))) (node (node (lf 1712271) (lf 10201096216) (lf 7674737337554715590692) (lf 1712271)) (node (lf 8781505959233624260750) (lf 138548935098396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6376005647) (lf 792718755963994124) (lf 6376005647) (lf 6376005647)) (node (lf 7315726417) (lf 738667307118886924) (lf 7315726417) (lf 7315726417))) (node (node (lf 118208171548823) (lf 918841537910636588) (lf 7305793455477668479024) (lf 118208171548823)) (node (lf 135802102669463) (lf 12080021544) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1071938083429924884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703804) (lf 747675609374965774) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999886538786652302) (lf 6420169582758764707864) (lf 9002947964452679057476) (lf 999886538786652302)) (node (lf 4362575901) (lf 138550008840236) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 90170356072484) (lf 15101321431) (lf 15101321431)) (node (lf 3440941) (lf 8707601875600417259542) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 1062963868517138464) (lf 11208417415)) (node (lf 59926672416781) (lf 7895918118056491204636) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 8265060184905422045248) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 108857557303323) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 954852741669879836) (lf 1098968476817227812) (lf 12013723795)) (node (lf 12953460909) (lf 95668115193886) (lf 12953460909) (lf 12953460909)) (node (lf 6510223433) (lf 1130537656284774412) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 6789194529629104635916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18143619768341) (lf 12080930868) (lf 8707800048277673082928) (lf 18143619768341)) (node (lf 31339772715033) (lf 1135017065582231592) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007709) (lf 1130517865746268182) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 8781695092272004923406) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225560) (lf 86871619387416) (lf 9002947965552190685254) (lf 10625756967207516225560)) (node (lf 16980091037) (lf 109962840309806) (lf 16980091037) (lf 16980091037)) (node (lf 15101313232) (lf 1130517866820010022) (lf 15101313232) (lf 15101313232)) (node (lf 3359031) (lf 8560172038198548529174) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1062939679260966944) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 94568200896536) (lf 8781713142954398154832) (lf 1026919682161262724)) (node (lf 4362477601) (lf 7822320306140008218676) (lf 4362477601) (lf 4362477601)) (node (lf 1990819) (lf 138000521166896) (lf 1990819) (lf 1990819))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 8560036937906308562980) (lf 9887652997285959254020)) (node (lf 8707709976289488437388) (lf 7084360458003596869660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 8265105225299742343240) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 1130537660848177232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525703317) (lf 1008913529518686238) (lf 882796792335859750) (lf 117108525703317)) (node (lf 101716973740197) (lf 9298077834343338311710) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762089264516544363790356) (lf 1130531059349127182) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1684411689229664342) (lf 1044912086343942156) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 1302683) (lf 13422362691) (lf 8781532985775163473976) (lf 1302683)) (node (lf 516157) (lf 7084360466799689891884) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 107760394469408) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 738671708655091732) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 1062946276330831904) (lf 4630618117)) (node (lf 1035927981061849222) (lf 7527136356769936703512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728707) (lf 138550545711156) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1130517868027969592) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879698046982) (lf 864780748853870616) (lf 828752497295687716) (lf 9961448981879698046982)) (node (lf 97318524477583) (lf 109961632350236) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 138552693194836) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 1071986464089030764) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 116561319460904) (lf 1098969576328855590) (lf 47830836387863)) (node (lf 1499191) (lf 864786790262095912) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 882790749048438804) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510779576) (lf 6125057700878335901710) (lf 16510779576) (lf 16510779576))) (node (node (lf 846763051944411276) (lf 1008923977362178134) (lf 8781713129760258621496) (lf 846763051944411276)) (node (lf 1564843) (lf 8265042159511796252716) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 792723704772952100) (lf 16980353237) (lf 16980353237)) (node (lf 3260709) (lf 8781695095570539806740) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 1062957271447273504) (lf 2617368583)) (node (lf 7181033515) (lf 116558433779736) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 117659958689846) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 107760394633284) (lf 6912794663) (lf 6912794663))) (node (node (lf 14027202701) (lf 107212853018652) (lf 8781541981979301953572) (lf 14027202701)) (node (lf 3288719405) (lf 900806791724859422) (lf 3288719405) (lf 3288719405)) (node (lf 12322920488879407054918) (lf 1130511268005314572) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7315529777) (lf 936825693675978764) (lf 7315529777) (lf 7315529777))) (node (node (lf 100615985488019) (lf 1135001675037114412) (lf 8707746005082144538672) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 1008906378532012072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 85222217744406) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024097) (lf 8560081961807954444302) (lf 1024097) (lf 1024097))) (node (node (lf 18144022470681) (lf 7822122132363240767512) (lf 1098986069003272260) (lf 18144022470681)) (node (lf 4094009373) (lf 98967723868206) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1071946881670430756) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 7305703369191469744150) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646727) (lf 3309929) (lf 127550328864800) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 783712100156768284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874311) (lf 8265096213702441074752) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 1044943975603830854) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944596496403) (lf 1008895937198424092) (lf 9003074047650059616292) (lf 15944596496403)) (node (lf 12282405043) (lf 7379517371482252951582) (lf 12282405043) (lf 12282405043)) (node (lf 123159329734856) (lf 738675560569667598) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101521842143284) (lf 8560081960708442816524) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 48930482233367) (lf 12215148598) (lf 1062946276331159600) (lf 48930482233367)) (node (lf 35737953443865) (lf 13690830888) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608356753915930) (lf 1130531059885998102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 8781325800401094754324) (lf 3195149) (lf 3195149))) (node (node (lf 1351843) (lf 900803493189976088) (lf 1098987168514900038) (lf 1351843)) (node (lf 4362592287) (lf 9298077843139431333934) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 1130531060959739942) (lf 827459) (lf 827459)) (node (lf 3211577) (lf 1044917583902081046) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 828753594659684384) (lf 1597573)) (node (lf 25841275035655) (lf 8264925054926368129048) (lf 1099005860212703320) (lf 25841275035655)) (node (lf 106115624304824) (lf 109963242962996) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 1130533260654116912) (lf 7852597349) (lf 7852597349))) (node (node (lf 11610988683) (lf 3383707) (lf 7231916400593078714404) (lf 11610988683)) (node (lf 61026184060967) (lf 7084369465202851627036) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 138551887888456) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 129752774836312) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626117) (lf 94568939094056) (lf 9002893904764476096550) (lf 99516339626117)) (node (lf 103916265447573) (lf 117658348077086) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206597) (lf 1130534357884059662) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 6051198666989325418510) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143888187405) (lf 1008918477656555596) (lf 8560181064089500958776) (lf 18143888187405)) (node (lf 516147) (lf 7379517379178834346028) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 114359611818016) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 8781397857995132813332) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1155205) (lf 3391829) (lf 882806686598234144) (lf 1155205)) (node (lf 57727112241189) (lf 9298023787849274884120) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926090784102505085681668) (lf 7896071254737473241142) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1130531062167699512) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 918841536568459288) (lf 9002839860469435924516) (lf 11745222791)) (node (lf 105015105872015) (lf 112160655638556) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 698136016963354636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976881) (lf 1108015258624950299) (lf 7449976881) (lf 7449976881))) (node (node (lf 84023517438318590189256710) (lf 123158389325864) (lf 7231952435987167510576) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 1008901980485435432) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 936833944576983060) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024123) (lf 7305649321597894688782) (lf 1024123) (lf 1024123))) (node (node (lf 8117414155484147122316) (lf 15033172035) (lf 891820484265033796) (lf 8117414155484147122316)) (node (lf 1466523) (lf 8265060173910305767468) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 891802890870751259) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 891795194289324054) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 936857579513495584) (lf 4765048839)) (node (lf 11745452171) (lf 123155503644696) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 7527172407557188288576) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 1062957274601717828) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 878297595318222876) (lf 8560226089090658467876) (lf 1543675923)) (node (lf 35737416605737) (lf 6420241643651337650206) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436448841) (lf 1130517865075179532) (lf 5436448841) (lf 5436448841)) (node (lf 663601) (lf 6789140486433576091660) (lf 663601) (lf 663601))) (node (node (lf 118209782210711) (lf 918829992434565166) (lf 891809489148756016) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 954868679756480552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 792718756635082774) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 882783598196326414) (lf 3162371) (lf 3162371))) (node (node (lf 53328528793625) (lf 711652306692849688) (lf 8781713136357328388164) (lf 53328528793625)) (node (lf 12953559213) (lf 100067235512366) (lf 12953559213) (lf 12953559213)) (node (lf 53332287299617) (lf 1130500274633703462) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506479) (lf 8781442895090918227990) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13490135173) (lf 3482023) (lf 1071984262045827104) (lf 13490135173)) (node (lf 130303739125901) (lf 954848888546983964) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 117660629778496) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 1071965573368102982) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 10469531676) (lf 7231916401692590342182) (lf 46732801155093)) (node (lf 16308953267) (lf 7379562407478526738462) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 792718756098211854) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 8560117989505461846028) (lf 16980549861) (lf 16980549861))) (node (node (lf 48932092846101) (lf 900827140743299136) (lf 8707908134668730171440) (lf 48932092846101)) (node (lf 11511056563710483300376) (lf 14227767336) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056413) (lf 1130534358420930582) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 828743699054985236) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 1008889885857480728) (lf 9076843028238220197958) (lf 1351717)) (node (lf 12953575607) (lf 117659421818926) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 8781695096670051434518) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1062940778772611104) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 7379508360984463310872) (lf 1108015258624950360) (lf 88859811084653856798556166)) (node (lf 1597507) (lf 7896161325630509187124) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1130537658700693552) (lf 7315693605) (lf 7315693605))) (node (node (lf 11610988677) (lf 878287699444989976) (lf 8560081973902582349860) (lf 11610988677)) (node (lf 34637770711055) (lf 7822284264148849655836) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 8265105227498765598796) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 138005084799064) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 98966985670696) (lf 9002902911963730853926) (lf 7822122132367603810436)) (node (lf 134702859460757) (lf 810742494416699432) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364884) (lf 1130485979774369812) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 747675606019473422) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 13691805772) (lf 936849883469054008) (lf 51129237020685)) (node (lf 1007659) (lf 7527136367765052981292) (lf 1007659) (lf 1007659)) (node (lf 8389369933) (lf 138004279394336) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 882786896731209748) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 1044936275599491104) (lf 10000375941)) (node (lf 31339370061861) (lf 8265042148516679974936) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747322053) (lf 7527172402059630149686) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 1071957874639224888) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206178758790) (lf 1008895936929988632) (lf 8560172045895129923620) (lf 783713206178758790)) (node (lf 8781505959783715651750) (lf 116558702215196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 85221546655756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909393) (lf 1130537662861443182) (lf 909393) (lf 909393))) (node (node (lf 100615582834835) (lf 878297596391964716) (lf 8560118009296671146032) (lf 100615582834835)) (node (lf 105015777091751) (lf 918833285130780712) (lf 105015777091751) (lf 105015777091751)) (node (lf 999917328870719638) (lf 1044920335634071572) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 8707601871202370748430) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 16913031292) (lf 936856480538820676) (lf 86441664369572614550798358)) (node (lf 2056347) (lf 116559775957036) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 936838887815544859) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 7305649325995941199894) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3514795) (lf 1071965570347876384) (lf 1630343)) (node (lf 1417261) (lf 6420178592157042720796) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 9298059838636526469184) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 1098986071620747332) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570224147) (lf 864780749122306076) (lf 9076734923155465437220) (lf 5570224147)) (node (lf 11215908654132681343016) (lf 9297933719155262193694) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 663625) (lf 1130531059214909452) (lf 663625) (lf 663625)) (node (lf 16443662515) (lf 8560027917512914272268) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 819754099167117364) (lf 9002902917461288992816) (lf 7896026202252887867526)) (node (lf 31339772813353) (lf 918844280247222312) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691760790363645214744) (lf 1130511268676403222) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260675) (lf 8560181040999756775438) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293661) (lf 7084261376612771282968) (lf 9076870048736472842308) (lf 53330676293661)) (node (lf 12685058205) (lf 9298023799943902789678) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 1130511269750145062) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375413) (lf 8560117995003019984918) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9597722763) (lf 3162487) (lf 1108015258624950304) (lf 9597722763)) (node (lf 103915460010125) (lf 7527046286976412385308) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399367) (lf 7822338331533634011208) (lf 14027399367) (lf 14027399367)) (node (lf 8389501005) (lf 138002668650576) (lf 8389501005) (lf 8389501005))) (node (node (lf 86321931657363) (lf 774708756708950046) (lf 8560081975002093977638) (lf 86321931657363)) (node (lf 31339638464533) (lf 8265006123018195828766) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1130511268139532302) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 882782498684698636) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893333) (lf 12886237248) (lf 8781713125362212110384) (lf 10268893333)) (node (lf 106115288719513) (lf 16912449576) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 91269867290656) (lf 2056415) (lf 2056415)) (node (lf 3195157) (lf 1062930883167911956) (lf 3195157) (lf 3195157))) (node (node (lf 88255274378863047984037892) (lf 6715389545532692463640) (lf 9003083073541012045894) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 100067638165556) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1130504673351368752) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 747687700647411744) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 936838887815544864) (lf 155655)) (node (lf 810742502000967812) (lf 7895981166252251250712) (lf 1098992666073038928) (lf 810742502000967812)) (node (lf 35737953509409) (lf 8265006135112823734324) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990891) (lf 936845489918836784) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3449251) (lf 7305658340891777351716) (lf 1155085)) (node (lf 8707655931444491223180) (lf 8264925057125391384604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638077641) (lf 7896161336625625464904) (lf 15638077641) (lf 15638077641)) (node (lf 139104127639757) (lf 1071971070926241872) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283283) (lf 900806791725080606) (lf 8781478932684030279718) (lf 117110136283283)) (node (lf 93091568025198314593337380) (lf 109961766567966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 85221681332238) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298262528114529304756) (lf 8560181039900245147660) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 237595) (lf 963880284506996808) (lf 882806687940509752) (lf 237595)) (node (lf 12416622745) (lf 8264925065921484406828) (lf 12416622745) (lf 12416622745)) (node (lf 2056395) (lf 101165472088096) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 6789140490831622602772) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3539277) (lf 891809487940616224) (lf 1089541)) (node (lf 819750800901554310) (lf 8264961083723387158552) (lf 9076897092324469669996) (lf 819750800901554310)) (node (lf 1614019) (lf 117659824472116) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 891813891691561016) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980775231620) (lf 774708756306296856) (lf 7231952429390097743908) (lf 7527046286980775231620)) (node (lf 91277957943850287122169870) (lf 7527172387765978988572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114897932) (lf 117661971955796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407344877742) (lf 1099005862830047336) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 109964249595944) (lf 1044926379995103270) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1008900880973791272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 792718756500865044) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580601) (lf 78071231414286) (lf 16443580601) (lf 16443580601))) (node (node (lf 85837127663780156267462668) (lf 14227767363) (lf 1062950674377670712) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 105564659515436) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 135250333057056) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 8781587009179482718228) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 936856480001851424) (lf 13221798021)) (node (lf 1400875) (lf 7896161310237346398232) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 112162400469046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 936856485035114564) (lf 7449927719) (lf 7449927719))) (node (node (lf 14027202703) (lf 13087473688) (lf 891802892078989348) (lf 14027202703)) (node (lf 1450033) (lf 774706000279437342) (lf 1450033) (lf 1450033)) (node (lf 7449747471) (lf 1130500272888872972) (lf 7449747471) (lf 7449747471)) (node (lf 7315726385) (lf 792710503452639244) (lf 7315726385) (lf 7315726385))) (node (node (lf 100615582834823) (lf 954857689941966892) (lf 7674728336952530599984) (lf 100615582834823)) (node (lf 100617327796375) (lf 900819985864507432) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1130534358286712852) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054572732) (lf 7231916388498450808846) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 999903581552459926) (lf 6641530511643681980440) (lf 1044942872669519940) (lf 999903581552459926)) (node (lf 4094074925) (lf 7379508373079091216430) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 1044925283906158628) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 8781388851895389683734) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 1071971067906097184) (lf 13355901063)) (node (lf 59926403915789) (lf 8264852999531353325596) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 9298077853035035983936) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047028777) (lf 108862053744710) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161207443) (lf 954870333855924252) (lf 1107975676206186532) (lf 14161207443)) (node (lf 105564995961004) (lf 7896017198347805163550) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027432137) (lf 698140415144149006) (lf 14027432137) (lf 14027432137)) (node (lf 13724936101522781798452) (lf 7231916387398939181068) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31337759301653) (lf 12080144436) (lf 8781587024572645507120) (lf 31337759301653)) (node (lf 35737953542185) (lf 13422362664) (lf 35737953542185) (lf 35737953542185)) (node (lf 778323) (lf 85222218203158) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 9076861011850404134926) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516209176) (lf 774702701744554008) (lf 1044943972181147718) (lf 10625756967207516209176)) (node (lf 1564735) (lf 7822338317239982850094) (lf 1564735) (lf 1564735)) (node (lf 15101296848) (lf 91269867700262) (lf 15101296848) (lf 15101296848)) (node (lf 3408183) (lf 8707745990788493377558) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1071946878649925664) (lf 1106053)) (node (lf 8412526040113556504708) (lf 7084333434206809341976) (lf 9076861048134287851600) (lf 8412526040113556504708)) (node (lf 96716463925156082222497824) (lf 7896107282434980642868) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8929278100447367282850) (lf 1044931880975925296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797112474035109892) (lf 3416479) (lf 8707610890496253411364) (lf 9887797112474035109892)) (node (lf 1433647) (lf 7896017197248293535772) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 117661166649416) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 1130538760359821392) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190661) (lf 10940039198) (lf 8560172046994641551398) (lf 99516071190661)) (node (lf 134702322573477) (lf 112160789856286) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 1062934733740933134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684411689229533238) (lf 1062926485121859596) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 1269907) (lf 13423370312) (lf 9002893914660080746552) (lf 1269907)) (node (lf 499763) (lf 7527082324569524437036) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 138001863180320) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 8560027921910960783380) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 1071953475719790624) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 7822284261949826400280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 7379562420672666271798) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 101165472350264) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480971) (lf 878307490654584856) (lf 8560118002699601379364) (lf 10671480971)) (node (lf 131403519221927) (lf 7822338307344378200092) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 123159664394326) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976937) (lf 1130534364192292972) (lf 7449976937) (lf 7449976937))) (node (node (lf 47832447000599) (lf 117658683621416) (lf 8781713119864653971494) (lf 47832447000599)) (node (lf 31339772698647) (lf 900815587817930792) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1130511268542185492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135256306679992) (lf 6493992582353198022670) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990878240020267148) (lf 14362632278) (lf 9003074058645175894072) (lf 990878240020267148)) (node (lf 1564827) (lf 9298059827641410191404) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 828752501791981604) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 9076861015148939018260) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 1071964470836232224) (lf 4764852231)) (node (lf 11745468587) (lf 8265105198911463276568) (lf 11745468587) (lf 11745468587)) (node (lf 5839069255) (lf 9298167919530025418806) (lf 5839069255) (lf 5839069255)) (node (lf 16040927463) (lf 138001863344196) (lf 16040927463) (lf 16040927463))) (node (node (lf 1712305) (lf 774708756574732316) (lf 9002902910864219226148) (lf 1712305)) (node (lf 35737416622121) (lf 963857187447570462) (lf 35737416622121) (lf 35737416622121)) (node (lf 12322848423588385046542) (lf 891797947766325260) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 860241) (lf 1062926485121400844) (lf 860241) (lf 860241))) (node (node (lf 118208171532435) (lf 11544059948) (lf 8781532981377116962864) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 12214255656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 738675561106538518) (lf 53332287348761) (lf 53332287348761)) (node (lf 1024065) (lf 7231952417295469838350) (lf 1024065) (lf 1024065))) (node (node (lf 35736342749213) (lf 7895909108658213191704) (lf 1107993268392230980) (lf 35736342749213)) (node (lf 8389107757) (lf 7379517380278345973806) (lf 8389107757) (lf 8389107757)) (node (lf 53332690018337) (lf 1071946879522947108) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408175) (lf 792716003695263766) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13490135175) (lf 3342697) (lf 129749620555808) (lf 13490135175)) (node (lf 90673421238059478307602444) (lf 864776894657396764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745223) (lf 9298113881832055013440) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542600) (lf 1130531063107223622) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 29138736029715) (lf 1008913529384468508) (lf 9076861023945032040484) (lf 29138736029715)) (node (lf 12148170899) (lf 7896026205547059920926) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1130493675953225742) (lf 5839167571) (lf 5839167571)) (node (lf 16980549875) (lf 9002803818478277361676) (lf 16980549875) (lf 16980549875))) (node (node (lf 48932092846103) (lf 12214362166) (lf 1071953475720118320) (lf 48932092846103)) (node (lf 94298575369917379513745432) (lf 963886874261880872) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827037) (lf 1062934734277804054) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 738671705165398036) (lf 3244301) (lf 3244301))) (node (node (lf 1368227) (lf 918817891967893528) (lf 8707908146763358076998) (lf 1368227)) (node (lf 4228309039) (lf 112161863598126) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 1062940781927301158) (lf 942183) (lf 942183)) (node (lf 3277113) (lf 1062931982679998486) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 936839987327189024) (lf 1138823)) (node (lf 56628003282983) (lf 9297942723055982067736) (lf 1108013059601662040) (lf 56628003282983)) (node (lf 106115624304816) (lf 8265060178308352278580) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258181) (lf 1071953478740197424) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758472331) (lf 107212852977692) (lf 7305703376888051138596) (lf 13758472331)) (node (lf 34637904994319) (lf 100066027552796) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162629) (lf 8265096220299510841420) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930401964) (lf 138004547862616) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117108525670533) (lf 107213926793256) (lf 891803991590617126) (lf 117108525670533)) (node (lf 101716973625493) (lf 123155906297886) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1107970730014720014) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 6051207674188580175886) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477261) (lf 1008918473160097859) (lf 8707755016679445807160) (lf 33537319477261)) (node (lf 516139) (lf 8264961094718503436332) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 114357464334368) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 8781442893991406600212) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1220741) (lf 3424597) (lf 891813885987192864) (lf 1220741)) (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1062950677531951160) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 954852741401444376) (lf 7305793448880598712356) (lf 11745353871)) (node (lf 131404458746023) (lf 7896161312436369653788) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 1130481581190922252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909417) (lf 1108015261108060268) (lf 909417) (lf 909417))) (node (node (lf 84023517546404981246148614) (lf 138549404860456) (lf 7305739412282139934768) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 11677319208) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122609976533143) (lf 1130517865612050452) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 7674584203072756809742) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 15033983072) (lf 8560181070686570725444) (lf 1302559)) (node (lf 2056371) (lf 112161729380396) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 891802896575283236) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 82469277925398) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3318163) (lf 108857557303328) (lf 1171591)) (node (lf 15772016811) (lf 138548666662936) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 7822320312737077985344) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 1130533261996294212) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422724115) (lf 810737553593761820) (lf 8707800041680603316260) (lf 3422724115)) (node (lf 3288703017) (lf 7084324430306089467934) (lf 3288703017) (lf 3288703017)) (node (lf 6510223437) (lf 85221547114508) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 7305649320498383061004) (lf 7986913395) (lf 7986913395))) (node (node (lf 6715326495144419672198) (lf 954870335063883822) (lf 8560181059691454447664) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 963875879145439272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 1130500273559961622) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 8560172033800502018062) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293663) (lf 6346391613663047041048) (lf 9003074065242245660740) (lf 53330676293663)) (node (lf 12953559197) (lf 7527136368864564609070) (lf 12953559197) (lf 12953559197)) (node (lf 6510288929) (lf 828753601303609382) (lf 6510288929) (lf 6510288929)) (node (lf 3522863) (lf 9002803823975835500566) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646745) (lf 3195253) (lf 1099005860212703264) (lf 1646745)) (node (lf 97318390243469) (lf 1008892084880736284) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333810761) (lf 9298167925027583557696) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 1130534361642156102) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 13087506460) (lf 7305703377987562766374) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 7527136360068471586846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1130500273023090702) (lf 16309215443) (lf 16309215443)) (node (lf 16980549845) (lf 8707691942095406694412) (lf 16980549845) (lf 16980549845))) (node (node (lf 48932092911641) (lf 918841539252813888) (lf 8781695110963702595632) (lf 48932092911641)) (node (lf 106115288719541) (lf 1008923970718318632) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 1130537656955863062) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 882786895388737556) (lf 3244303) (lf 3244303))) (node (node (lf 29140078370853) (lf 10200875032) (lf 8781713137456840015942) (lf 29140078370853)) (node (lf 12953575599) (lf 123156980039726) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1130537658029604902) (lf 1925349) (lf 1925349)) (node (lf 3440955) (lf 9076843001849941131286) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1071947978161569824) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 8264952076524132401176) (lf 1108016358136594520) (lf 88859811120682653817520134)) (node (lf 565315) (lf 8265096207105371308084) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1107982275759226928) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758472325) (lf 734173610880778264) (lf 8707655926492527198244) (lf 13758472325)) (node (lf 61026049777679) (lf 7896071240443822080028) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 117661435084876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909419) (lf 1062977065811017832) (lf 909419) (lf 909419))) (node (node (lf 7822230220957885309074) (lf 105564055535656) (lf 936839987864404006) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 864785690750451752) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 85222083526676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1112522164304265398) (lf 792711602964267022) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85835946946058649289785356) (lf 963886881576763476) (lf 8707800052675719594040) (lf 85835946946058649289785356)) (node (lf 94905178124558540946620442) (lf 7822284272944942678060) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 129752774836256) (lf 6241755165) (lf 6241755165)) (node (lf 3178785) (lf 8560172037099036901396) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 1062950674377408544) (lf 11074117765)) (node (lf 57727649128485) (lf 109961363914776) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 7896107283534492270646) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 1130537659237564472) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171597) (lf 1008913529116033048) (lf 8707745998485074772004) (lf 1171597)) (node (lf 8781442908838841073806) (lf 117658213859356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436432399) (lf 738675560435449868) (lf 5436432399) (lf 5436432399)) (node (lf 909361) (lf 1108016360619688046) (lf 909361) (lf 909361))) (node (node (lf 118207768879251) (lf 819749701120606252) (lf 8707691961886615994416) (lf 118207768879251)) (node (lf 105015777091735) (lf 954862082686615592) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 1130531059751780372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566573) (lf 8781388847497343172622) (lf 8389566573) (lf 8389566573))) (node (node (lf 86441664369572614550798350) (lf 5829873772398985314328) (lf 8560226106682844512324) (lf 86441664369572614550798350)) (node (lf 9224227824150015983770) (lf 117659287601196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 936838892849070116) (lf 778327) (lf 778327)) (node (lf 3457321) (lf 7674584207470803320854) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 1107994367903711264) (lf 10134610055)) (node (lf 24741897609229) (lf 7084261378811794538524) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 109964048269376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1130537660042870852) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 878307490923020316) (lf 1044925280483475492) (lf 10134659219)) (node (lf 106114751783085) (lf 94568603549726) (lf 106114751783085) (lf 106114751783085)) (node (lf 794705) (lf 1062934733606715404) (lf 794705) (lf 794705)) (node (lf 16577880275) (lf 8707601870102859120652) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 963877534721294388) (lf 9076689893756261417008) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 954873077803057192) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438467608) (lf 891797948437413910) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3285391) (lf 1044913185855569934) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293657) (lf 7379409281792660979736) (lf 936857580050448454) (lf 53330676293657)) (node (lf 16980091061) (lf 105564793733166) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 891803996086911014) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391797) (lf 8707691947592964833302) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11476770955) (lf 3211639) (lf 1108016358136594464) (lf 11476770955)) (node (lf 130304812884133) (lf 8264916049926136627228) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012103) (lf 7896125307828606435400) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 1044949473161969744) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516071190675) (lf 878296495940796446) (lf 8707655927592038826022) (lf 99516071190675)) (node (lf 64325255864357) (lf 9298023791147809767454) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972369477) (lf 891797947900542990) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443416757) (lf 8560172032700990390284) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715094462613) (lf 12885450816) (lf 9003074054247129382960) (lf 101715094462613)) (node (lf 12953526455) (lf 7084333445201925619756) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 137999849668640) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 1098959680723746836) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 7084324427007554584600) (lf 9076870049835984470086) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 7379562419573154644020) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 882802294390292528) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 792723697592205344) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p33197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x181401242aba682206a138c4b1088d020e15582710106096a9b9c52508c14dc642b8882a6df07bc11647638ec6203a9b6c71d08c14dae03f8024a6d3007c0535351a6a2157a97ec64b25f94d9e3398694a6cb0d0c11652b582fe4ad29aad35506e54d8e29c8fbea6c31e2c3ca47138352048a387c7130bde1c3a9afc1b9200d4d769a582ad21b24d6e2658f36a6b307ac326821ea6af19549625355880e401a9a9c28f01794d462eb9006a69f175c2af534d884219242938452a6970abc3af5349a1320abc1155347a4e620529a2c31b02414d0e0f5816b065e08ec099931b043d4d0642b87baa67f15ec259533d8c2619a2356c6570e3e181c356533b8996436299cc34521b94cde14a821ca66b07ac32085f2a5d3107c30f85030871150e214847925d115062a085790a854cce03487928db71b6c319860ea663141421c532fa65a4cbc09b5239884e48e2993c335264d04d62108453026a4cbe98c8818a65b19242968452a657016403c43558cba017422f435386a60eac1aa5329809606e409a52d783d24b5a993c1eb26394c960f58293043a02b43db932391021dda990c011001e055a98fc00f02b14c763208051043d11662148458a6371ee498cc8730f050cae031845c864f0cac1d18326a4b717142ef4f7580d2496a43fc1450b9214fa430c10d0b5e14720afc5f30e1a2184445887e82b7057c00c815a9ed307b401f820682cf3da47bd903b02ce3eda7b4d3191eea05bc7b4531982ea05a47d9531781be046a34dc5a30bbd026600f809924791a5e34d85f70d2d4c562d284bc8f8f21d43e35313835e037c91e47cb900a1f2a988c63f0cd14c3e12482a6a61b18dc107530b8ce61a92117c3fd07fe08ba984c3fb06994c1e06f8158a60b0fe420a41fd83d200ac13381fca2cf037c0905165a2ca459c3579162a48f0634923858aa60707bc32f822e8bcf1d3451a45e58bce15bc2f247e9910e1fa20d9c18b036513ce27986e0a603205443bc88b10ed4bfe0f8825100494bf6198821ea5f70fdc20852f98842015422952f78f5a21e64398878a5eb0bb41df52f3874e0ee414152f183de196c30752ef8cb6016c11552ed80ae03423edc8810fb54bae3558866906f221c41b52e98076112236fc60f0e721b7c2c54437883e10da973c88910254b9697292e7203608c480552e7847e08e47fe52e59ffe40ac11a9012a5c715dc2c484b4a5c307a40fe52df953229840e989caa5bb107c30b8473086d4b6e3b787aa939b06544e652d982e6141452452d785fa186401781fea5ab185c23a8668a5a70dc43d988890fd54b463818746a59f037c08e52cd838e0ffc354523b87fa48ea965c5ab087a12d22b1c18907e204ac0de44a783120fcc05581be838f06340e344a38946158c25352c998f21d3c65947498b621d22092c7370e8e1d2436d862d0c1d047e08f80110249001600580050932023a20dc1ed007218d418c820c8833106c1d084188eb701142224759801a1d6c3ac529f80ce4b22929c2df24a51e1e443878680130024000929ea59310a429c865d08c14b1e315866ea58b07bc1a0822ca58718640fe45158a2614542c5487d8caa08b23afc1ef0caa08aa3abc7eb0fde1d5c3af887d10d64b0638885eb0cd14a86004800125414afe17a83bea57b1bfc39752bb808a048295cc7a90fd94ade44488668efb1d7c423855c800f001c000877d06e14ad606f815ca56721cc3f752b1884e07b402380248efb03ec3be87eca55f13f42ae44af8c5e12bc22552ada55a19a2932c24f050521ee003800124c91df6445877c8ec71d8c43d4d139a2a344c2c552ad8f5221a2955c637008e111a954c857101d499607d92650ab91ea644587a8a54f11ec952c65325214a8e07083be8f63010c18f81208ecb1d943d8408583220212950c6170cd2498421c529f8aba499c21c529d90e6211a94dc42908b54a46214845c8f2710a49484117822e1e4a94cc4cf252f1d9c3cc52958c621a52949c6730d454a46330845ca51f197c116528d81be055a08bc89510b1041608b810500494a2e0808111004906c62d781b0a4e349c44e0528988521182943c4290cc21182942c18b24e14a0e0f78661045d4a061eb8416a4ff202c3b7c8810edd49f61ec8416a4f70e244fb526f831649ba414c895105149e6406877f90e61dfa438c88110e14996932877ca4ef0f7c93ac7370e9149ce4458808a4b71984116483da4b620f2417c78b10b51d9e3b3882e8f87223c3e1525f8316497a938c5b324df0f5c0d9526d901e215c3d7526b8b6212ea934c55d24cf2024932c88b1089498e3f088870f19217e2f9885f100d497e2da925ea4c320244458868a4bf0f940d9525d8cae1a8a92dc8950fb949660fb9000a4af180430386a2a4ab17d42fb86a2a4a70f542085251870648b2927c1f103e60efa926c24f0511492e39b83e30d1e1d2a924c8010f17223c3c5524781ce071a3efc88f0fbd49161769243849e0f6c1df5241830e16840d1523f87ba042c915523d836606bc1ee8120a47706340a181c6a47318cc22447d78f4e1aae44487b28d531aa42ff86aa8ed31da43eb47d390ea1f4a3e6c8950f9948de06f8024a46b06340e4523389e21472446c88f111948c63ff922f912a1e4a3cdc85d0f3548b61e9841090bf222442f41b1831604340d8522b831606c2914c48d0965) (ReplayFast.packedGroup 6 0x42ac869846f1f1618fc21081ef00b64e747df80d50a5228ec22990dd1032197c9df539da18a401c02d834921a611bc947939d21b91fc61a490d321561fc4844823b200e17942eb89f4a78713f49e0c5d70ac14ef60618f368fe30d24855846f1f1618fc21081ef00b61fc486e865f277a3efc294845310324efe439878321aa0cb411653bd9f1642ac3f890dd2777016c947527180624b5493093308fe30d242378527269a205440d88131116215c444876d10da1fc4421855d09fa141c28290db217218cc213803b0896124c8039271213203240618ed91e6e00a40ca807b011d49c680384fd069236fc121840726fa0dd44f580f724e14ee611d92fd25d74bac334528f83de0d2c9474a3b884228ea9dbc40708322d42117c1ef045e070a442d37121311e1680381b902721e14387c7fd110a1c3a1a1c1ef0686197c11440998b6602629b2c1ef26c94ed642d8835911e20d2998c41f0c2e4cc29d7c349275e11829d3c34904f612c49d38694a74b49242074dc3a1ba1c8c86d451588424e92003cdc31b7e13f400383010a2a436a9d9c069250d1b6e1a48669267a185486b90db0db64e9e33993a6a7570a3c9d552c18c7a4b029d8c41f08714ebe32c93a6a75b07ac10f537f83d619049bf40838cee020a9bec04126f94eae35090d90cae4c2a9d4c65b274f1adc86c537d884e0d2431f9311267a18449be90d6a58321bc44292c0a74307bc9d053a58a52114a99bc1eb266d4e8e35d90d8a7430d047ba53998c2a4c429b2c65f26c94dc63688348a677498498850d581aa05a409b4133830604ca29cc65308c64a42033c42900ce14e422f4c4b8b5614723f5c65313550d263f590d50ca60d2423189ab8852017422e487d8c9e19ba3f5d0c50fd6015c79b90d526764dc486247eba18a0d2423190d50fd61c9486990dd08ce149c85c803b00f206041c08fbf0a82401c2f285d7189626ac19a887d21111fae862834908c643548698467217218a43f580c31e6e19bc99dc64f26751fae86a834921a6119c85c8463007642ac84c93710caa194484490dd00f2015411b833125fa058c3f55371a1aa0d2486984672172118c314866ea65f187c28486eaa5a70cc496992fc8eeb22243ba47eb8f6622243f59354826700dc03c400b801604ca3f9c8950fe60e7a1a4c34900ba0d2402490d5218a4cbc02c805b1f7e422432687250e4e434c86e90db0a524d3436b833526e14d3e0b687769423277c9a78a10a6bf03540b48505006203ea9aec12f08a54d3e1ff81c2a65f431421080492156016402d80571f7e422479b832f0c9a434c0b7852908a62064439878326be04e262cc62526cd28ee2968333265d287620f8848930f1084454d34f08a50d2686a8349110710a4329847f08b91c460f78f748e1b1c741a9452382fa01e21a4d0d5218a0d24392872721a6437486d86490a4e1b5c2918fbf26ae422402a934d1036215c441870c8a4719242108053265a206c42b88830e220cb419a908903de21f21a4d0c52156316450e866b090a434c85c834921124e3485c90d3130e401c29193a121b9148e80390d321561c8486d85030bca102c2eb85611466211420c888b0192202476c802d25d1147e28f85710a450d26855938d03de08b41a590dd0a4e19241a4832d0456261c855842110923e2c06f8037200e4d3c229804f26ba3cdc84c80b1080e009445288af05ae494c45448498a0a00c42ae88451092222c42b8809110610e42f58710943b431462c89872156434c51d908900f200dc7c58175143a1c8486e93a1200d4dee02a937a9477434c86281ef0caa08b403c834b007600dc86e90b91f16149c2828175147228ec278851b0ade14ea4c3c16302fa434c803898721124e8486e807727314e8602a939d8a4e4d3c9a65399a00e3e2c86990ab0e42179486d83270bae0c046084987a00e434c0b1842103de1954116822b069604f40a590dd0c92149c9a78453009e3cdc03b898700e202c4012534f90262224421934e98b342ac86284211f7e014c869816f0a523164844864d065e4e6262cd39d218a3efc62c90d30a5242ac0b7866b1b7e07bc116822b272e0fec4f99007273e42649ba8f37038606e44f0539f880e0b5c5189253140d4d469a88452a73b01dc62c539b81aa141409b855d0f0a1ff44254c599f7e42ac62c816f21a531667df90c518b24224855832f0c9a014c21090d30a524e66229881b1032215c43987bb0f064d6409c82372132401c06181b91e6d28767c590ab21b60c9c1808a1c98b319540f7822d218a4e5c7df90d30a5219540f7822d04560fec855900727324dd484c8407083231629ccd0071f7e36fc79b81c303722c0a9cbc71d0a814e567c5939382e6401a99cc16d200d205e29285272672057207cc02d01aa14140ca80f88eef013c21085290372114c09a8817001622043bb80aca723109c224538fa1a64e360bb9006a7170aac229535b81864d6a9c4c5af035d4e1e2c0857b0a754e161eb81aca70700c428280d5087204dc9c0c8070f0322243c0537f865e087a9bec4b1089509c6213804104e117a62f685eb0bd214b4996833326e3206c9b88710a6f74d3415592fca6f34d342939351902622244219350a5fb07ac97e536386620cbc9b190dc90bf2024282888b108a1582338c67110bd4dde18d811ea6eb0ab43af53418c06)) (q (ReplayFast.packedGroup 6 0x8e435d866921b221a4433888b111220243d9801f043a0094147860b0d4d1ff61a4864124e208e43c2c0c321311e0e1a48641051a05f40c08f8b215608ec938428d86921e147df828d00961ff479b42ad80b607bc156822a851b1e0c5188784850f0a1c1d2828c8f07434c1a48fbf0f06012c79b87850ffb07bc02d8053218a19843fe822a8f073efc99c8fbf0f0a17a486e852b03de008c7ba832d00b61984115828f10963cdc44280c9200e3b640dc807b027202b43c188730ef1212e3c283490ffb0ab415c93a321311ee623c92908f0b3efc86993391f7e42243fe805100460d2432081eb0f72118c23c90b90c2e36f43c2909904724bac98e47859b7a3efc844884b1e6e434c0288a490f0936f67df90890ffa212c79b834900a2008c3dc84792172185c231864103d60cd486e8a49213208e414992eb043929267df90890ffa014401187b908f242e423190d301921c8c8038ed921b600b428185d725d2499c2b0401f806e0d2430b841f003e01f476c802d087310e497484fd10a74d1486d484b818622123fdc56d073e1fec42947b9a1a60144011805d069229246de81831f161ee484c82391b8201440f590d526364c723dcd0d31b7a060c7c59007277a0354028802314920174994878310e61ee46e08051004601741a4864103d6088414f884a9b7b0144011805d1b7a370619a90dd0cba4a426dec05121a6008c524805d069204cc03c8f8b007642e420f861708ea4e0a524c42914911ff67df908900a21ff4231908900a2008c437c05d1476212e30990d88ffb434c7df802308520d24855816f146242240f5864104760cbc98e87bd0ffa212c43792d50cd242e430884790a8613f42ae8a498a4a14ac1aa90dc946322140f780230cc2017411582ad1e6e3dd419690d31f7e42ac0b78a310f0b43742958784946307bc011866100ba28c47ba4a3b8d6e0d22518c42926d9205e9b9855c902700c499846db80ba184e32c9290895f18f49759326848b19cc34840238046434c9ca8a311f7e0d2401181631b7e00dc06f82450c221854309861721b6435c85c8517084e047422584af096248f2122ca311f7e037c01b8059110a0d2486290d308de1b6c01181630c7e10843328dbf048a08ec03c90ab09124d6c064881721b2401c22988131112210c51d84fd0bae156a51dc42701be047498985b324aa112a122c63f048a4adc9884a31a1a64ce401142718c5e09c24c3c1eb0c7e1084988886711121ecc409935d043d22a61fd92448ff721743fd46db8db642223f7c05b03de4bbc32d82b3056e22a23dfd38f21551dde17c81208db707bc1a486d10d6e426486c82af25dd17a602d936488931ff43de434b8d524362011c4490046401c86990c502fa3efc294834908de18fc4c3402386924314869846f0c7e10840118fbf0a524d42011c02306924314869846f089218fc210805901be205c9a8402380460d2486290d308de18fc21090ab04760d2c7df852927164dfa1a5d0ab218a434c1a4846f004608ec22480370c7e36fc02c80df06964264122888910ce4b549889399267a42e430890db21ae109c9d38517095e48f4967424583d610843d98813048a087a1a5c44901be016485590c521a60d24237802304764dec86e80370c7e108433286bb21b201e445188a50cae12243f786da848b114c196852502b9008e844805b06924314869846f089200dc3328dbf1b8236f4011835926ca01e486e84890a4e4d3421388131032222443988430f0615742af858f06963efc2a089f30bd2426412280c30f7e3cdc80388750b9e4ca442880dd099215b22f4c9f300b607bc1a482db0d7628c486c837f0cb608b21a5c1ef0682037c95a928d044e00942e480af07fe0722011c05b03de0d2486290d308de112431f842121560d2c7df852908a620644398783004642640618f37200e1ddc0dc828f02720cb41134023869218fc210846f0a52114c40d885710da07bc1218a3b0d764b54988802321b242e42f4865b0db643721a5d0ab00b6434c01b90c5069219946df80df0696206c42b886d1476426403c928f09121cbc06484270c66145c967844b0b6648f251dc34908de18fc12192d526224e6499e86bb2172184486d90d721b2109c28b867325761bc4978434b80b60d24237863f0842114c9a6852521ba0d2c0ae48a9845a0ce619c83be8fdf219c435888910e6204c3f784530a4a057419693548fe306540474449a1a61fc484484491f16431451d8fbf030222a251dc34908de18fc210852908a6204c40c888910e6210c3c1855d21aa141c19a8dc29153431486984491f1636fc45490dd0e46436c28393712132032480385e51db2175c0ca8a4927122742454c34908de4de23f8c4491f160d24862805b26ca4374869846f0a4e4d3440c88730f061fc4196834121aa3efa3f8c05b03de0d249d4822c8893431451d90890692434c237863f0842401c45487f1069242ac11d90d308de3e2c22490db064e0c0403b8b3a8893401c1a4863f21a611bc11d937b21ba112499e90d726fa4e740f583490c7e1ee49d5821ca6fb0d24869846f0c7e4cf486b90071f1649c485c803b084e36fc27e854726fa12bc76c81af032a179453b4449869218fc7c590d308de08ec93890b90c66401c01d842710d621cc4238077278611229cec873108e4f0251dd0c50692) (ReplayFast.packedGroup 6 0x7ee0f481fa83ff07a40ff41a5830e06920d3c187034d067e0c3819e8343061c0d04435883e10d221dc41f087507060c481c0837b06240de41bb831206ea110c1eb0441114e2108452843b07ac10e421b83d6086a3fac47510251e76402879c8f2320143c847e590ba20923a4c8570e911f8642b881a8ee7215c3b947bf90ea208a3dec8870fc11d6e447875a8eab223c3aa47b3911e207a3aec8950eb91e9644a87e48f4721cc3d2478591021e8a3b6c88b0ed91d2e444874a8be721942f9478390c617ca2b6c8550ad91d86428856c8ebb21342b6475b909e15b21cfc7f7073d1d5e3fc839e8eab1fd41cf400d8eba00323a5c75500191d263b0800c8e8f062c9c4474580aa4d621aac42906a90cae214832a8c3b07b498644f38e7213ca0fec61d03f91d0e39b8748894f170c253470f84824b5a370c4270eb519e61fb92528a6f195496340e9831e03a227dc7390dc1096e0f8825a845707bc115422983de08a2248c42b092106b60c581ac835f062c0d741b5831606d2107c1ed041d08360f6820c841307b4104420b83da082a113c1ef044d111621384448897109c22544618e7619e222fc7370e8d117639b874488b71cdc3a144478852117a17bc1f305ed110e21684fa840f07b410341c5831a07120e5c18d0395070e0c681c288731cdc3a5434b884e111a1a4c4270885019e32e8066851b01949ab408383e2020a116c06126e9087e034928281cf109c95540238b62492a00fc04f00aa3cb2003c3b3075a0d3a000c001218a008c0278f37051a01548448349000e030c84c824321560d0402c81ef045a196c9d14007800e0004862802300aa42240f7804f1e6e0a3402c9007003e42ac1a08227016e4a347c580e702e6434a073c001218a008c0278f37200e02fc76c8007051a0154844801f21560d0402c81ef044e02dc9468f8b032a055c073834b251e36fc4e0853b0ade06ba00fc007000243140118055211207bc0278f37051a016421c80df003e0cb411380b702ad007e1468001218a008c0278f3701864264803840700aa42241a58525043e118c02c928f21ba0d2431f8757003e0dca21cc001218a008c0278f37018642648038407017e3b640038dbf1f1606540b889eb270a27021a5c001218a008c0278f37200e087c039800700aa42240f7828d00b20d2c21c8341215605c47c580df260e02bc05b8451804a180c115443983de056c05b8226869711444f9421f800e00048628023009e3cdc14680591b7e0d2403c80bf007600dc8038ed921723e2c0ca846914e227b49c481ad16be0f7407a8b3a803f05dc869400780024314011804f1e6e0a341a481812156001c1218784800f01dc1a48001218a008c02a9089051a05f47c590d30c7e11bc93890b90076109c0f7804f1e6e0164003813f029600940588226801304ec012400788a22d82000c007051a00049d087be80030d248448001047242649de828d21120d240008239213208ec855886f08f242e48698463000e058c02c804d27263e2c1a580c9065a084c76c928d00f600b40db8439015a1dd44034001869221bc23c90b921a6118c844864103d6001c0b1927125aa3e2c43488671116222440487b3001242ac21c8001005a087476c80c921320a4c05f8f368013434c9c6800780120a3402c87930012434c00384612155001e146800900b2434c1a490890c8208ec10f870f21120024214828d00b2116c9b183490476434c00f828d02fa3e2c004842900b2116c09f845d0bea181429b803b0a86111c012848f000d1c3e844800908520a3402c845b26c60d2411d8525253e437497e870f0f791186146818100b236fc1a48079026600ec01a8f8b21723b64282900708ea065451c93891395087e03c803b006e42e47c5821988ea49c200fd0b908ea1e0a004c28d21a6002484493a12156087c0be80df006e198400f834908f242e430b84630852016494f846121ba149431e82190cd21d5c435837110e60be442392af0241086600490890cc20a349d090ab043207bc14680590692090c9a4421fa1a600248448661069211e485c846308520a3402c8f8b0a0a204c404888b108a205a004c3490c82007c23c90b90c2e434c231828d0f064a7c86e821f006e037c1a5804d1e6e1ff4292800909fa140c09090db05f20c6c855823b0eae0dc23fec28d01be00dc214805908c24c1c302870b815e00921a5c28d253e43743c183490c8207ac30b81c9277208e485590990186032479b8ed9005a10e440788570f760884147829f069510e614680df006e0d2430b841f0871087e146929f21ba0d24320801f08f242e420f90d308c610a402c8f8b109214949d74219947643620e4c64103d64bac10f401f865a007c3889088803f11e485c90d308c60a341a48641253e437419890ab0f06007c10c92a124e213f42818f8b21b600dc06f9344803f118c869847921720d24146929f21ba1e0c19890ab0c820cb430b8059003e1c2c7c5803701be4ad42928537039219a44358873108e157427e850310a50726196828d00b24a346df821303920ffc50c470b851a4a7c86e846321a611e485c83490c2e107c21480590a0a204c407880910ae222c43288450aba14943858461266a196434f90d8803f118c869847921720d2414687830c8207ac30b842900b21ff47c5803701be4ad406184552132))) (q (q (ReplayFast.packedGroup 6 0x208c7c680009f7f035c02d8823109a000403c8027007600d401b84c3219242dc76b8a39093201ec405876f1b86023a79ec6150cd128e60168a3881af035c581cfc110ae3cd4000886310fa18943648f3c9423130c00048858c3e4ec206bcfc110ae221442680d70002130c5084aed95da2c0c0958c3e95db04bc0968aec94233ef46db9087200a3efc0dc8a1102da431a7e0cfc11f933cec36780009f832744511c00109861b3c8644a1193be28440e1821307fa288a7dfcfbf18fe2b364f68b61025a2b327dfc9ed16c204bc5a34f8f852608727c6c0d126962a9a7c5c03b1db718a41a54dbf93aa3b4c4fa4db987fe070a646c1c307fa0ffc1134a4987ae48aa44ac3f9038521364e8884d1e6a035c78b8f390a5222140008f1b0baa1794646484d9b72274444280d7109a225400084c300023ef42f28a48909b213406b888513a203246dc80011b7e130c3928eda9b7f00042618fbd200a36d406c81b916c63b4c5664db993a222140b180d7000236e478b8f3b1b7e3ce27c1c52d21cd3dd67e085271f913b6e7de90c7200a36d476e81b9191a3b4c5814a49a18e29248024db993a2213400080c90986212263fc3fd0385298617780e8912b016c32a822e90a7214c85790850472424a426ca6101ae000442688951d863ccc78b8f391b723cd402985291e6e3cec000884d1e663b0c24c8c7f1e723c6c76d85d50c4a4c546464f37805a18fc51c934708a52256000889510ae22245534ed980b6214244ac9d1000229840b180d71db23cdc01b84c3009642dc8648ed7200a36d444a802d147201ec0dc880710161dd43b78785015a02440f2828f04ba100c17388489e6f000406b8a6113a23b6479b84c3218d3cde26190b721923b5c8028f89005a28e493c80f89dbb14a429590d09db3130c7de4b05865e08ec5a348098c2e2022524c1b90baa2c12426c84d00ba207c52490bb08e6437a530c0d714c222140008f391db23cec3148edb90ae3cd4000887d10c53b6678b81631b7236fe79a80530a5218fc2298819253a157c2ea8f1a9b733c5c02e835510463d0c79683350a5630fc1c0835294c32984314800110ae21f45534a6193a2221406b80011b72060c6df88651da6130c7de90051b8606e45304ed38b8e07126e1ced7200a37060ca8f889b7f0004442803b09863b5c6da8dbf112a06bc2d98c809b7f3b5c8028db51f1206545554db9800227446dc805b01a221445534db98076035c0c285170002274444284c31f7a43248549087219e012c197823b0c2a07226dad0c70baa4012553c4c70986433228bc5172471274602e929a90af017440f4825891e0212262cdb71b76162a25fcfc30372402a14ed3ad033b1d243dd419b893210da06bc19d1b7e0164412801102ba05641fe819b01ae207c01b8035000248d42e3885709863c6a0cecdbf104a00440cd80d7006e00d40ce800085371894337419d80b205740ac83fd103e48d480285c710ad066e02c80d7103e209401d884d0001036684390a9046e425a06bc8250076004402c800113a236f46df815902ba0ff406b80d91e763cd443188510da63cba06cc4c3098e4334428884881af06dc01b80350076009c00080d71d863ccc78a8499246a3c6c2b7857b032a06bc25a8aa681af130c25f84c5219236d46dc8ed7216e3e24843807b083e28e40f5804d100e202c3a587750ede036406b8005015a06740cd829b053a1fea6dfc0711049274602c89d09b7b016494d49d1a53627448648473216d292623b84712179209602c929b104a000403c81811e62130c8544a3b809a0a4c320821c94631b4c36090e8904b00044128a309473126496e4a3180b24a6c78d84c320092746236846521790c7618e8518912b124c24c849b216e432c425c62f0695209602c80012536209442585e5253622542618f2f1e7217545b18c8d046e149c79693bb1e8522561ac9097218e101c2ea841918b5223e2ea8b629097016494d807902fa209400080c91096179442b4889a4aa21f242bc85710c6130c43e8f391e2a18a431385d51e66147c2828c8890af3cd48638f891dae131c2ea8195219a2aac43e87470c4e322428390ce90974a6c000884b10a2215a425c001111e212c2618f2d1e763b0c78a823b032a2222425c88f10961d1c0d785b3088a130c7968f391e763c54799864d04760862447d0872192431c7c48ed7047617540ca888b96c622264328a70904b0004412884d0c5221f442b488781260092442c4dd0001220606f930702ba0ff443ac5c7246921ce327929290df01ec0ca8029011e079c3d1877090cb16a40d7485790ae218e26184c11e7d21762d285e290af3cd426390cc904b2094863846d21bd21562bc851c90a7214c84e82372119214e11d824321052146157884f8cb608aa426c84d218e119485d484d88e211ac85b484b90963e3476d908b21be431c0ca823b08da29c2425c5d5104a2d8c555884b04763e3c0ca8edc90973e0c0ca8ed29093425c36990c88eff1764964400d8efe0032423ca3313c6073c4e8482588ee11ac86448238cc2111a40fc653088d206e0b49382902f05a49cd413580a604d2409c6412685203e0269324901319049dc422f831a08ba07cc17301f1201623793988ffb108499647f983d24b0a3fbc73725a1068e0c381a2837f06240df47418e6a1d02100c1e90401) (ReplayFast.packedGroup 6 0xc5432545158a2a1fc6067920e8a2b145491180c31ece130c8fd877780ba220a28ac0c31ece11dc28a870b898647ea28ac4d301863d9c28a864ba2663b6426392248a2b017428a8479062914561088127026614548d845618ac2488c90e847108ce483c324d2a723f5158623a921c8a2b0d4c58244bd82160f742d9922a862b483c8ec921d062a1b4c8c086170c8219a443492731472032478944b780664ec40ff84fd0eed0c5611c82350476460487791b1007241f47e18faf062e032406182071e263d9c12e802d00f6126451c927f01210ae625b857309790ade06f870b260d04de15c884e81b33dd42948f8281af014c28a40998dde183a001c0d90006035c23180010c963cd404c85611e2e014c79c8529056e17a47a187fd10324c644318cef19da016c32d8ed90fde4dbc19690d51e2a00dc18a8f1b01a205b40d4813701a6046a15bc0d90c963cd42b08f171e7214a4000800301323cc40b7886313e63cc402d865b1db208ac79782b7273e3c6a2b0c09901b2192c79a800301ae000479c93bb1e86192478d805b08c6175429385611e761954242828d26de3ccc798832d02ee293c50e88811e2915869dd8f430a4e016c431865b1db24dbc79783411e6205dc12189f284eb0df4208407f877e09d433b807e89e7197c11542b385ea13ca12bc2570c1d096e316873281b3284406c40ed8bfe1a4206cc0d701b221243f8407f80fe096a06cc0031092192c864809901da036485440ed8caa401402d828d0bd2265206cc0990006016c424800101ae202432590c90caa08ac147900502ee03b406c8fbc81db1584424800101ae20243259005080e05dc04c80032192195402d936f04560fec24290b71b7636dc2318347154e0acc07683bf1f1200dc4408a3307ae0f4c98b49959f7a08bc0dc816d1dba2782424c0010da61582421cedd1f791fc6863847f21bd1586001805b0fe21582404cdb50baa11fc80547f18002000c02d8851154e192e9d980028ac34a1c84b400587f2105a001c0010006001436a8f2e8ab708dc9bd40039422000a25fc64f2615088630d807b005a0994048927f086d000e0008003210e01747df401f8af2146a001c0d7000a026400f847f212e0a4c8639005000236d40018fbd02da03660dc85e513c636e450a400381ae001404c801f08fe036484b8293090a42dc8639005009a118c02c84bf02e63e2498392b5036e0cb41a290d10c9608843da87b724e64c8c056800325d2289225fc05901ae11fc24290b7218e00046da800508c603b47c4803711024c1c06f92b5117e285445e83fd01a24dac15d40ed8a0a00c426c843481b3431c80280011b6a42a406c817701d9007e0028001003e158404c800501ae118c000884900ba11e43f88809097e156c80347f180b2001406b8463000211e43f88809898e3e3494482390cb242823f8c1270002401c7c64561800a035c23180011092017423c880881db17944fa409980ee035a00fd09b0da6437a002c0d701da11fc0028f2d1e6a007c3268098867f14140b4855c8133035c23f8f351e72118c0008f1b01323c5c29487f11446114a04cc00101ae3ce478d85d5090a3ccc23f8f3508c6016442180c91d8600b424c809902ee05cc7988f15256a0cfc9838881068a48d47a1856f0af6149c25a8c9c81330164676843509fa141478a80371102037c08e88bd117e290c04c8024886b158493384349087058c0be8f15006214142b08845108649cc97392e9269a3d043908f42800b035c076847f000a28448434005942200123f8c5d502da157a12cc03100f612643f84005809a07ac06b80ed090a11fc2318001218e42dc039807700da03248028db51dae01ec01684991b8609647de816d000a3b849748995144b1c9c8674005805a107c403880b101a1d2c3b7929d0ac2034c00284fd032604724cad0a91f7a43441a98a2484b30004983888101be05741fe92350ade15ec25a8999132a0094553866b010a09643514ee1a5d21c848674dc39dae00b47c48dc30a0a023c93f843481db03b47e44a23a53a2062426d2570e3d03b60768a22902f169c22d4139874a06ca076c00100ba03b47df8f2c81db017400080ed1e761ae48468f3e81db0174000908501da131c944865921c503b606b847900ba118c000884d102e03240768f8d009a131c944865d0cb23f1c80790f11dc205b40dc83350a5628e49c0813881db0174064842901da00dc95a80df260e0cfc91a92890af215bc2bd8605004a02141d281b3262e4b3c42fc31b0a3103b602e80c9083e01340f584c71f1a4a2432c8f931dc200c43fa807b100e202c3a5876f000a03b426f885e9f8717540b9885e902f035c02e8463000206040c1804d098e4a2432e86591f263f1c87883350a56205a426c0d708f20174426800090bf217c3fa44bf9f8612fc844900aa11b1964944508982da36fe2ea8dbea10b035c23c805d08c60004404c04d098e3e34944865d0cb243c486088092165156e02586410da6426c84a861725aa12bc0e4886b214a4a7439190a30a06174c2b0812f0ab5401e369909b212a1904026861725aa08640e48867065a1aac51d8fbb256a3e12512c16f066614ac5124fc18c2e19a27dfc4c7251219648484f8d898e4a2432c90e8960749cc43492d4909b131c94486592181035e58180d700b621347df8079006a)) (q (ReplayFast.packedGroup 6 0x101c11b8b508b9f3c4c83e81e707b607848fd80db21de487418b81811f5e06b47fd8541032a14a45544561a3f63adc75d80db21de0a44899864d03ce00e4315820d07b6078490e825923020a4c385920f0196493483e8b2f269e08dc7fd91b106df01640c08078852300e402d888a83f718ac10541e7a0fa07848fd80db21de00e4103820b0c5618d40f38079070e1cba0f3c0db21de18ac911863f243a18dc8ec846704b2460402d805900ae44cc7fd8f6705264d3a0f0d1fb01b643bc01c921d04b2460475d8eb708c601dc0f091d903f6483c06280cb090e3d9c7899223005a01ec30b81e7040e082c31a922725d249cc43484cb262248941218239236244cc18987ee83cf18fc8ec8f13005a41f406d90ef0072487412e81e7041a18d491392e9100e202c973876f01ae02347fd8193032a4c5c7d741e7a0fa3c4c8ec80db21de487412c83db05120eb4148841b062e489c7d7851f035a14240f34291a0fa46048d88411048605dc20389ea83f747ec0f091d900ee01b406d90ef0072487412c91811d763adc2698489111618ac899820d04160f6c0fd91b1046e130c7b380bf20fa3c4c15c8177093227ba0fdc1e123b201dc06d90ef243a106c18b92271f5e147c28484c31ece02fc83e81ad1e26079e0b989cc83c3121451e922281b709648c080db03c2031490781e7090a1b4c91141e7a43a0784062920f01b602fc12c81f5050e4604789826103f647ec23581e71ff6289459041fb80ae096423c86132302483c360922483c3036c12c918103c23fec02c8291241e120c0fd91fb1446120c95241fb9ece0a4490780cb1e2601ec12c918104c200ac06d848303c23fec5128059007648741b792231f16124c04887730f5e07ec527807886df18643fc846f052f1ea44349310852307847fd8f6701b6016414884c3098e213c8fd41e181b63d9c0f0920f0522130c8fd805d098e213a148c4790e15079e093921d23f61504294846b175507860938f6701b607d490e82592302032c2418f13050e41f4130816d0372065c7d781e1030646c411e8407158e225458f41e193ae28040e28ed30b9228242a68a06832f06e403d82610056012c0f480d5032a02343b587710ee61dd43a587a30f5e02b42f681e1059e4b8206dc1e9243a09648c091d903ce3fec06d823f046208f491191332362016c0cb80c50196121c7b38f1302661c9c025807b1f5e489c1818848832f079c7fd921d23b241f40b680db04b24604118913300b608fc911865526de0cb4115828f047a46c4019862303ea483c23881971ece02fc789828705720dbc130849900ee2ea20cbd21d0baa11c40b681b900161e7c40381e3154e4ec497481931f5e13f4913818326ed002e02587750f02002c05640dba3b248740cb806b0c9241f48ec921d01b63ebc282819700ee00cc12c9181142a098478980cb241e0a4444740db832e060c06d4291a3b248747d7850516be168c28d81998af2177a0cbc1e71ff648740cb920f0fe215820cbc1e71ff607d490e82592302032c789828720fa09840b689e681b7079c7fd91d90066188c20f81e9243a09648c08eb51d7246c40b787a1241e03140658f671e2641f4025807b0372098420392e10f4e1eac3ba874b0ede1e1405680dd01b6023404881e509160a5c1488199032e173c3fd47a183ce3fec90e91b102de476412c918108e2158403b93b720f9158690e81e71ff609641b780bf1ece41f40dc8dbe86df134c8ec81f523023c4c14382b904c2126450141e7a3b2487412c918100b2289458285611e2602fc0658f6720fa483c23885d5193a46c4203817719de1e843f681e703ca064c0db87651f5e05f41b747658066188c55382fd10221d940ff436fa62e4a3417c832d06dd33be12c9181144a00cc31192730f522a9c9d881ff1f5e13f417c8a4f22cd32760c0920f00b209648c086d30986488c8fd847f00f1079e203817703cd158612c9181144a2c1402c80330c46487413092e10f561ebc3b792a90ac22a9c9d884371f5e13f424c817d259e483c0c980c5011a01ec7b34b0583ea487412c9181006e00d40388faf1e260a1c13089e702e641f2553c5052761293e0be818123620bf47d74a3d84b2460424189ca944b08fc118823d244644cc14691b09447288c911427d84fa081a511c6bb109d285631192e124da4ec2324c47108ea119c90786492445284691189cb8da6483a445c6550c56207e9b7822b041a22a410547f182da41f2325c6370419157e1ea84110a2b0eb414443158c6e082a12cc0cf01863d9c907864b0a2a3ebc0618f67243a033c064920f20fa3c4c0b981950baa130c8fd855f062a3fec12c81b90ee21e8c0f1455f81863d9c3f880cf241e41f40648f13243a14547d78173032a175426191fb00b20c5412c8771253a222c4e58181236208ec2af92230a4a207a4e5c9cb10ca28f212cc5151f5e0324789802901863d9c03d907d032a033c90787f104b2023c8ec84930076039c7c5844521de488c3a3823514e1278e13b820a932b05a4440c0d70a5220663be88188ffb00e4103470f8e1e186495647f18ffa1fc2427c61324492126018841f01aa00349af47fd88c6487423b846b24461fac8fd4515a43a030c7b380370a2a3fec0be87fd23f6033c404c4c3241d1ff602c80cf00f20c5690780c31ece118c23c847f2446) (ReplayFast.packedGroup 6 0x324a3e8c3d7245636e40858c43245603ac0d98bb1010e1f4460a87c516cd2e061508a099b7e1792268c0ab054f0a9c79884d08fe70fdc91e4683879a3d04372879111261a0a3eac24914111f063f987c104d10a869418b0713be28fc0ea8b8105420f5c8448faf168e2cbc5b183f10256092416685a91eea2d842e080ab0d421f525cac79b054d0a864ef8b07250628fc0ea8b8105ae0a825c0c3d721122e545d683f1025616a475a8f751f5e028c5d58b81178e2ea2150cb07147e075494183d72112277c60881b3054231047d780a31eea2f3c61e8aed187e0fcc5e3c5c101561a8424584d91e650a861eb81b30fa248ac075808721120d9409587c505423ebc0518be3178e2f847ba838502b6106426c80cd1fb50e3e1c2841485430fc41248213071e0a823e8c67b0cfe1a0493a80a319050a8605582a0871f1f3c3e887c30fd248e41c78336982307541eb90890b6616d42d48c810d2e310464886811f5e0d940958735079e2f8c12482130eae0bac60883851fbe441403282268f8b0f1c3e247d58faa0a9a3e2c2eb06ba07dc18287c504dd4a0e9418a3ea50b18c41045283960e073455650e783ee0fcc124867f04d21f043e680ab0d420a9a3abc3f103120e7c3ab87e90fa6439a3eac1c10f371e6c3ea527f87ae422293cc5a31ee90c1e16b81f704d20e6418352718f8e48e2934c20924cf18d43188438a4a7028c942524b8b5a0f647de52458b221a042719224a47b0b8c928523984920b3413646838d0616743a0523787ca49d2916c3e503611f163de87c4a44f13b4000522589161292911c62d26cd4876111930893bf277c583427587ea09d2907c2e5082d43161c1841893bf277c8628c5e90bb13a442e51b1813a025401250c5839e43144ef91b1155547ee3179390a18b42640eb81cf218a476692f874f192146c684c8aaca3030f8c2d3845ea267122c24f50f182261472877c7e90f2d42661f09098a1d313d4074483b8f2220ea84cc5a91e292aae84c8a9903ae2aaa4bac97503ae262a871c0a121c5439e19b81b90541438e0d682890506042486c49dfa1ae277a86ec2e5083128ae2e18a2aa1b70a0c86cc6310419435e17290aea1ab0e2420a427ba4be16d413d92749f1b0f5416f8f8ca1a713c429e50d18142497a862c0a1155542e62d38f74a167122c26850af871210624efca3f02c6074c0e681d5215e277a515c0ab0381277e4ef8a2b0b52316a857cc93155a028475a484d8cae2132855c3f515eb0dfc2084a2b94563c544ef4a2b87aa0f844efd2df145607640e789de945728ac0e68af4a14b171c91d509983a2073c62d509185d6084c3ab87d3054542261fa9088a11b0fd41ec908986fe1052843c3d91f5d3cfe1ff8f3ea10b49d433d84a4a0fb170c098844f25320702799cf3309a1401e07881a29ff70ecc1424fc988220eb41424119823248aa7e1c38508313efe37c845e9ecf022c7b34fbd8dee117a7d7c2e31f1b0fdc20b4f898b5229227c1c7bd06113dd62e285e09ecf10c47a08f2f09453d0e79784a09e830f1c2cb808b01ee069a79fc0b710e93cee2d185e09e73129479781a69e6b02dc1604f33a52e0702798c76910613cbe3df878e9e5b19744d54f1b8c6a082278bcf5f20da06e47f64f15814206ca789c51d0a323b86022884a9dbb41240ca8f9c9d870fd41bb922c9d77010c1034eb986fe106275ac5a924dd370e2d481b29b7f0e246ddc0cf083136e61fa837d08291c2e311870a9b6b05f49834cef82ea14140189269276132763158b218072082a582c23d0e152aa642b847f029601e242bc47f10ad0dc60ff82ff06e106ae01e8123031606ac2c54a4f80be48da51ec64d04390bde07082f6944b097416e4a23854e1f4c3ab4a1580c6184a442c509110904de0308136942319043344a098fe61f041364a07807e082a501c29305b9202631b88088fe3010c3f844b78c4612da500c5c9246927ae007820c93af0efc36ec6dd05ed2736959840906e91c4e01e8712801706e400549cb80ca4b1218fc0430c6a0c7c106488f907e14ba445c6190e15213e31b8047089518ee31d86689023037c18b81209013011c9c84517808a145a3b0c4a50f7e1d82323c647266d1fc63158621862e08320ffc2ff03fd11ee329847a83ff18840ff419b8c46066a240c4810cdd1e86176835086e34ae41b8479f8c8e08723c2c353065e2d1a23dc47b06551e06329866e86271984115427d862609f23bac49916b91c2e015826125c1173e028832f2759158631a820c852f00cc234829703fd096617683fb06a1036e06d85cf08fa09648c08561142119262b7853e8bdb17d494845cf84b2460406d805d144615863bb80da83cf029415c41e1827e03a206dc0db23f602fc06588091ecd036e0f380db21de00e478981e1041a0f6c2e741e1a43a47ec2b0922308de18fc0f080db21de00e431b863523b2489c397802d25d2201c97380d706de3fea2e7c1e704b24934144921d23f61584911846f03c2036c8778039230217b489985cf1ece03144e545ed875a0ecc02d822700f208ac1bc83510c0604f497f45cf84720a4c597456183c247ec06d90ef243a18ac2b0846b241e03147b3866f0c9e132c91245619d6e3aec06d90ef052244cc0f380390c5608341ed81e104b246042b08f6700ae02fc03c907d05120eb492885cf2362)))) (q (q (q (ReplayFast.packedGroup 6 0x634458889911c225044828089025204ac14e533188c611d423b8dff1c0e18bc63e477d9c162574707877d1ba64ca6994932d88ea1202994c2010c824c8c334932790d249cc9934201846a08023becd551c1e00ec01b85e9264e37fc6938e1f101a11d428281690a561df2993c03b006e37fc3fa8d26a64b17fc34a53238c2e18646ff80471b5918f631e866898fb12ac1a549998b1215dc98a495d998a16240c78577032231f44ae8025084e37fc9918e07096a12647058e070afe15dc2ee85d313314c8e0c8818f18fa257401284271bfe10a47018e0b08ce063424380eea62b12d434a495d98fa009c0f78dd303da36b41d383b90506182c312818f03160ebc2bb83b50d26117c39387210dee1be46fc834f1c3e048c1988d2705fa25723a2c1ef1ba6015432681ed1b5a063c0c686ab25ce035c9a684531aaa387c2928161068a0cb46fc82330e894bf60c7819126814bae2658cf498fb00ec0138e0b1bfe00dc6938cc50aee1614282851b25d6381c971849908e201cc63e52eb8c4a15fc2c284870cde194c3288e031c3e14ec2338527190d1dce22f86968ed71bdc28e4451831a03be1508d80804f114401380ef090300ec6ff40ef804e3314709845101de099c100c0391b5903be2bb8589085e12ec0138cc51c26127422883a707720a240c58a7d006e349c0ca8d80804f11441d383b9051216242bb86cb19be00ec25d8e5500724b7c24080731ce2009c68780c51d0612642328ba8804f39c401c8dc90c4607a401b8d41083e009c0c5807b009e367c0ca808d00e21dac3b989c30e961ebc07782008903114424080730c2514e60398a1489031b2c75684810d963ab429c92ea832f05940cb52eb831a1aec74f847f127b0a846cf48ff80f60242110c49d044111461d383b90512251422844818d763a7a228c481074e0ee4144818f075e0644975931525be250c22882c1057a07bc01288ff127a1ad4670493d893a4c8a47fc42719be395424c92fc88a34b7c0c78191127a23fc75682951bde07bc22848ff927a06440c680bd031e064498e81ef004a109c47f5323884e1ad472c52dfa6464b7c66f5315a5d612041d383b9051216240c783af0aee064425d8427004a07bc15e931b263a24f4991931519bd4c8e13082651b914c7698e8299052637ca98ec5890afe15dc2c28cf1052a344a98dc191031a02f2975c481074e0ee41448589031e0ebc2bb8191031a384c6628e171b5a4c7413384bb084e00940f782bd1ba624f414f80bd19e912061d383b9051216240c7857703224bac7098cc5263636b4133931d097212ec213802503de374c30285fd122a08d42408e0ea63b36b4133818f0322250c24d849d1c0e37fc21380250bfa120c1a5531b874e0ee41448944a633376c1498cfaa62b330465a8cbf0526098c49e4945831e064410581ed0bf600924a1c18f0322250c4a2802491ff06344a288ff015633ec24e8cb4a627063c0c88915122e0092986c48526134c2411f82391b554c266e382311bd54bae365818f03224bac01286050c161a8a975c3a707720a249758def19be06440c6842708523954738802d0c9a01549868dc904c2188c11892e126121e9a986c5fb04154c263558f8f043a4d4c68752fd818a3a0a975c589031e15dc0c881ef004a109c2fd84bb0d96337c975820b1b914bae2138e550bf6196c130894509323a0c9758e9f25df121c33752eb847e245a49ec18f032224f449d8024a5bf098c65f41bb825a06ea3fbc5ad07be1fda40cc52710324d3296ec08b03493cbe21684290a791c0626b8591011606947978700a5af07c40f782baa5a3165480352c5a4be00f462d52c3829e054c01247018b224892379c6f30e02183a95cc3fd0b9205540e352ad8b7231d2955c3fd0286070a94fc5c9028a071291bc4cf0ece2102555c5c9028a071a137c3fd02a2070a135c26f072209aa4efc8bf03ae228244fc89f03ae22f2161c5af0dee4a7a150cb070542074c1618a3e931316a42f042a18542317a4bac4ef0a96143a161c2a1160e277c4ba8aab0586075c4c451d98b6a48da62dc5b5255926268ec8093013626243a78c5b19214a862da929f87ca117a4b9c5b525410b0e1618c5d12e625d4555925f0126026c62dc5b5255a03f4035802485871d3462d42bf85860eb415f5085821a1d1a5e3c3dd178d277e1508b0713be073c62f49df8542277c62f4dfb89de1d724efcaad0bca2c1c94f818913be170c20585a92572043464584e9190a122c37092ab251e165c269925f210a033440e8dfb226a13fc89d50858b520f9492f8087210913fe27f875ca573032c0d7529f870e4a7a95bc5a9247d4a8608592aca53f0a8458389df25424a7a957c0a324bd4ab61f2922aa5570b645d852a198be30540e785a707024a841f28aaca54349d433d8c43254203ac9158aaca5432d9c5568bb105aa497c04387c4a53f0a8462f928f8e9e3252941c5a724e91d5e6d88756a47b197c114510585921f127f9c67b1e653f6e1ec8db89ec70f6486a4f3387b249d2798c3d721a932062e285e10ae214fa620c3d30706105261fc061044d30f616682490d02022c1364b819fe606e47b147d189d21792150c2a1160e277c5c087d098230b5c3e24bc7821606b23e8c7d1178e16d45f1cc950e9a324a5e7c63104151f461c48419058e1f445e3caad03a2) (ReplayFast.packedGroup 6 0x74444548b7874e0ebc57a48b58316063447188c911de237c0eb888b89ae3652431c5390caa0a6c01347af9af608f46c3477588fe0caa29cc7af11161ebc43183a7077222d4141808919c24c2429c877511a625023bac479142914e63d780891a6a22d41d383b90506218c67093090b1215dc25a8e8b0a7232f46c58d9b08e61dd229cc18f032222dc4698539142a009403b88f98316063447c48d38b1215fc2bb8585199e098426248b783164c4c01b85391a6236b466747af874e0ee445a82831a6a022401383af0576250c45b931d097e4c244698261127612043d792a9128228e498c494180764c4a49dcd0b052637aa469cdab052633b245bc08912860ebc1dc82bb10c60e9c45a8283031622dc302893b11a609840458db712aa1ee497148b79a6a02244a183af07720aec43183a7116a0a0c2c4818f0aee06444ae84b5116e3a2c231802512824c2458d82611b6611cc6e349418b1215fc2bb858512824a944c1495d831e0644213803b004922de69a808912860ebc1dc82bb10c60e9c45a82830b12063c2bf85770b0a064425a8e8b004a257498488b708fe260e4c18dde916f4c242c4857f0aee161495288b7130708c4262495d80e62cba4a1c3af07720aec43188b51a6a02246678cc1196a32fc11882930852063c0c88941123200924a0c5890aee00ec25a8073165e135459848639a6a25044c183af0772250415d85891cba0e9c45a82831a6a02242bb886312ba12d44c9849912864b0413080731751250e96d894292bb0ebc1dc82bb10c6063c0c8803b25fa0094305895d0d4e4c7296dc2612583130c676495d92a64c3448c4863831e0644232899300764bf4012860b0d4e4c7449d826110c5250672e83a7077222d41418d350112009c2c4857712ba222c67092c1096a1dd423684651ca11dd6984818d128201cc15087751b152506984818f0322250401252c1a612063c0c8803b004a4b044a0c94125b64c561309312a5b74c240c5818d00ee35ec47cc8a31196073447c4941831a0a844a082611af54b06236846b1d2133860138673074e0ee445a82830aee189462c92e30d2600ec2428fbd23f5222e1dc83af1115257667092e30da6336c242895d08d6335a670c4c119c23164928c6d319b539761d383b9116a0a0c01385890aee109c2fd86092629264e2618cfa9307130c65a48b59a6a06440c792b10b1215dc25a81ed007200947458089004e063445a8ccb08ca32f41508077197a062c2bf8577031a335c2ef85d511cf22fc47781cd121922d60c8818f03da00e401292b10c6222d46ed8039031615dc2c28d8b1306106c72e820d062e34b4290819511ce141c72549839b160e9c1d784111c4608dc2038920916b062c2bb8585031a126423288e31212260c03b88b5125207346be8239046e366c6c387f10a36366468f850513253a2e21483a703160ebc0c68ccf1c86126447189091b2206540e681cf1a6222d44bb81830821387e0f68039004934d66f18cd30112063c0c585770b0a064470f8239046208dc73f80011c5607b495880390fe2106c0128e471a6a3a2c290850911ce06546ca4e1f804e063c0c583af032206346ca8e1f03da18c401c8025041a233447d81cd039e229492889209c3f334c04483b9074e0a0c00082611c3e4c4a72cc18b031a23f446781cd114d387e0c580371a6a36b60ca8a6a9a4f073c16e4b1d85fe2c72662cccf098233824ccc4c11cb1261e20485d316b125760c682a11979248e392853e920b18941da85850ce6183c393872509f522e6377845e916f378c6ed8dab093209845d448999be6377c2658cf091170af498d485f8a0a20623bed2db01211d16393845e8c7b193c35144af8822101c0ca8a6e890308fc4454045808a4c5a228c6d10111086e0c7818b00860472100c67325e102264ae8e0f1c1602246fc8cc5004e0ee41d3821b040207b40f782831b5a374c01586190482190425789230cd224544348867011649cc3a284371c0611e46ff42019c1602242288df9074e0ebc6c08411040111464ae8e0f1c16009c228821b88ea1204998420182ee063c0c8807701de01cc01240ef8316063444e88a1039e22ba044ce0b12ba383c6628027031e062c0c8808901de4cc41008e1f0302355410d8d810bd2060c6e98d27032a12bc012842911d614a470144af831607b44658449846a36b210dc95d1c1e02240138e0b01de4cc40c0818f0afe16140c88f2f0a7a00946c081ed074e0ee4141860b0bfa009c0c682a108f211f44cc42018302383c0c781911aaa080401281ed03de36b46e98619046a12ba100c163084e10a46ff8e0300a620640c185051a4d03be0448e0b12ba383c2bf85852652374c9b281810a7e03bc231846f1046380a077c18d00ea03ba044ce0b12ba383c013818f031a02240ac8157065a0d041a28dd31c3e086c996820126464c9c31e421b8b0a15fc29d84291c3e1904292818f03220634998802503da36b430c823503924b04026844919ea4d4c10d40899c16063c0c88d550efa0a742138089004a07bc6e9429d831e15dc2c281911bfe04a4693851b0a0a05a445c88b7004904a60c7818b0aee161408e885f023502266aa805112ba383c32080271c161df49988cc50772063c1d38191084e4ac401282831b5a00ac30c82350112228c23c89871c05022602881eb0316)) (q (ReplayFast.packedGroup 6 0x277c1188de312ae33c24efce0712ae33d2224d3090891250e242930d0893383c2248dd282d30124318829702d2082a424c94319e9114632b86a682d30a049768088809322dc06580cf011201b402d805d02d218c41068317009105a61d3857725e605a4312866f0e4e17fc22f869282d3063448293090542383c6e9893d08d2260a024c0cb019e022402e805b00da031445b83590aee1614318841b041a14841d783b9057602240248127031615fc2c2853d043607ac0b48d391c16341c66b8d99052606540b289c482d30be40b48cff1c8634c4667807b109105a60c681691a5a347c23382a082d314a40c58169014e11444e749938b0a15dc28d857f024e14f4452893d1306029c6e282351d21260e73682351b6d24f66d982351ca1229669e82351a410a5e13c8bce843716142bb851b0afe049c29e8de71bbe376c69180a78a5214140b48a46804f029c7418027043637242438e9f052e08fc0678e12852f009c0538e8308fa39c42438e9f127a395410d8dc90c46118c99d8027014e3a0c23e8e71090e3a7c74a893d1caa086c6e486230066118c0c7818b27622a9c27e8d41006e048c17c8296843700e401380a71d06086c2438e9e843707b449e8e55004e029c741818f0afe15dc2c2819108fa3a5473889831d6214642818993043601bc0be80251ade3cbc4524993814e3a0c0138e95130624f472a847d1ce218fc30b81ed08c6063c1d383b5032206346a08031154e201c97380d71ade016401285fb041a0c940c0837b02ad260e01380a71d0611f4738863f1d2a24f472a861708c6106c71b831f1a820864677823b0a4e14a46f78eb7277635ba49ec027014e120c7414027804e24f402b8d0e927b009c49e80591add24f605489831bde24f472a8027001e029c74183b9074e0ebc0c680cb019e384c15d82891b3e0a4c18a81b925be2b524c1c05b004d24f60c6898312790dc619783709307009c02e89831ce1009e05380271d05260e2338e94804f032c0678026814f28c468789df014e264c66f804108f201744c14a6b831e06440f780690049029e53584d30aee1624259899319be0ee41d3818b032200d40648285014d29ae4c98cdf017e264c66f8191007e063c53581ed004a10a457a4a6b80ba39c402b8a6a95eb277c6874a6b8986343a518c993017e337a4c9c9931a1e021c02b80c3004d26660c781911c3d264e0c78191133237bc26384c31d5a39c4214865900ba4a4423f8e9f00e600940f68dc9132608d447c8d9e9333021c02d80271db226624efc4c31ce126662638eac886b174c21a499380e201dc4c1d2fd252125de0c684c309b60a846c8494583a22bda480c8b700ba235246ecd0b08da33fa45ac957128922b60c78191031a0a840398077004a227e0c5818d113e237444d81df11d9227e44f88ad039a240244fc1d9113d222e0c688b5111607644ef431380d20c4a4abc4c7098639d24aad3650a7d25162c4857f0aee16146818d13098233fa4a1cd0b047233c2484cd0b0a7239fa482cd811b3608e46be40fb803600743278904801b003407d4495892a1d72431c0330c46218c38548e38542235647188d508d211d473348e39c8639442378e4a91ab242473648d18bf617f401248b78c5e00ec2418c7c914b14a44cf44519996388c6c58195062e34b2044c451011225744524089916e336c04483b9074e07b400981ef0506371c9849314914b22dc66d80ef0112009c1dc818f074e062c0c888e3018a342c4528d9b128623541418dc7128a098469e88d1006e009246ac3b9031e062c1d781910c6200e410692fd004a0b4416d88d511be0aec761936e928b4c246e3865b047a065c71989cb1ad5250e0c78191032a34f401b8025085217ec73680370ce639440c7818b0aee16144a18079023a046c27385190e061a424a1c18d00ee0a84484c4671d21229645b8cdb01de031468580270772063c1d78191031a366c48481951a7a00dc97e8025261623ec15d81b9039a4dbc6b588a5029636d2484c8b719b602241dc818f074e062c0c888cd004a00e41418dc704c229aa471c8b719b6022401388e312860ee41d782c11211250e06280ee921322dc75180ef018a0c4c68584cb1cd9238e7518e510772063c1d785770b0a06446f582bd052a238c98482370c6200e41068e33004a106c18b8ea70a4234f4284895691c7063c0c5819114da246c01280371b36065469e48b781de022401383b9074e0ebc31284870cde193c32a92fd057a00e40628283263a2cdc1dc83af057a0b5c5c54863a4da10da29cc4c31cd903be29c80ef0cb64a4c01340ef81de02244318e870d7639fa431c53903de2574013818f0322218c3188039041a4bf4012936f08523b0c45b88e309323312471c429128522de21485890aee12d40c5818d11c624244bb81cf1275218e044853901de218c2c4857703de257425a802707720e9c14188b7128a19840399290928b16242bb84b5198a250c24c8073175211942398e6c9287266472148b7831e064401285fb0c121a52431c25d128222dc43149418072251245bd25104c228c2431ccd304c200023bac655053503be1dc83af0a72195411582c126de16242bb81ef12ba12d40c7857f03221dd4431807300ee00942ef88b7116a222c49d81d901dd24ee6ca88d39b2213046d1488b916a06344bb890312f6) (ReplayFast.packedGroup 6 0x29e02480751a9a01bc6be81ef00b619544ae829b08fe0614053477380de35f402d80491b0202243a287ae80df01246c38237046601ba262c5890afe15dc2c28e03011208f43a284c48a73354411b82331aaa0e2c6a744479bbe08dc701429d9b8e08cc6f54135826a090411d8daa826b36bc11a8dd68253090c11c8dd680eb01246c38d9b0482090c037cd7b07163602024c57f0b0a0634024816303060604037807503de4d944ae853f025201dc41188d5054235346c88d991a3e362c6d3805310bd04a632a838126dd01d602481810afe161403a81291246215a094c06f00ea10a44cc80490ee6112409a829d0252063403b80cf054211c423a8e7e853b01bc0248181030615fc2bb85850c5e00ec23c854325fa147422387230a7d04d64a18dc4825324f46ed407580de01d407dc0bf0186022203ac06f009201d403b807125fa0a6a03ac06f009206040c181630ee603ec2318075025222dc09a82970e8a022209ac5890afe15dc2c2829d1a9e33b46e384c51a4237146d580d5037214a43208134853b16142bb851b0afe14f446e8943053a37ac6a88ddf1a4618fc06a81b90a5204d214ec18d1306229411a893d1ad614140dc8529162104a60c7819109124ac429c40fb80921dcc0c0857f0b0a14f4037818f0322063409482a111aa22dc95880031306250c235877e80df01240c0818d00de015c02d805d01f61dcc14e82a08ee72414469838b1af50a76024818100de015c02d805d01f6003c0c185770b0a240446a853923f6106c28e4129831a35f46f58ddf1bce11bc15040fb8afe161429e83b9075e0ed407d8725058a0d5c0948899053a33fc73c8e751cce0a7c19a852b17a10a762bf85890aee16140c6829d1d7e368c68983350a5a06e4577429d8996341c68b8529066a3132094cce70f02357a024c049053a04a402b805b00ba01646a88d5519ce357c11c889e82530a74024818f031a022401a807925fa032c3a28773090a04a4484815902ae0d1407749098b0a15dc28d857f0bbe35346b18d5b1ace346c2ea92d88ee711244e58d4f1aaa08fc6b547458502250214ec049031e06341c587450ee6353c02c815902ae0d1414e80cf121219cc49d89558cb21a8a49dc57f0b0a14ea484cdcd1b8e1ae400047738ee6012402b805b00ba01646738d511abe08d444fcd6b01f61e062658d728ee71d14024857f0b0a0a743b98781113e0d14484853a9117118c03989df11a21a54172888b115924260248745053a1dcc3c0889f068203241c5818d1286242449d80790542033c01d877f08e224f249dc23519b6250c2c4818b0afe15dc0c6847d08f212d42ef877f127a12642ea8ab11616073452149099bd624ec22a8909252637ca49dc18d0542033c23b8de2921311f435c8de2913f15fc2c28d6b046a25546a84781831e15fc2c2818d02ae35ac11a8d5126ca1c442a24773831e06340ac8d6b046a354494381ef12ba356c76c8d73031a357c23482a10f020ab43b9478180e64bf23b9c4cb19cd0a760c7818d0e4a0a7442b81591abe35e42bf85771ace17842eb8527195d1d161c58049031e06346a6805902b2055c1a283411af60a74469438b80720a5a14ec57f0b0a03bc10d853a81df15fc2c2847f0a75012602480ef0bfe17dc14e800f0076063403982a10cde4a4446a429d8092003c01a808901de19cc0678d950d7a368a077c04901de162401d8577006a003c04480cf096a291a10dc6250f0105a62618ce8814f15fc2c281270a7a15dc28d8d911b32362c0538d1e81df01240078035011200ec2c48577019e01cc06182e505c212d407785f50d22086c09383af076a063439387230df205a41c5421b874e15dc22f416986ae198448488d5054236546c88cbd1b32362c02985291e6d03be0248037007200ec0078127074e0ebc1da822b053603bc316832907160d5c38e83551326086a077c013002a0e9c2bb860f11721a42024c1270b120e9c2bb804902d203bc061829d00f2032497e89df0ee62bd425a88d10d221a5417087450322063c03c92fd0b1215dc57a84b5045624ec012857f0bbe227c4698d7a927715fc2bb8429261624ec2ef888a91a3063c0c888d095eb15fc2bb8585090a257423c853d0bbe07bc001889f11a51dce093857f0b0a0b8c172822b0ee6291c97184790a7a000c985877f12ae2372523c3a70aee1a5c34a862d08bd277e0c781910c12182c01247738b120e9c2bb8485096a1c9c3b945398a721dfc46e84c31306377a46ecd0b046a33c229cc57f0b1215dc2c280012582131214ec05d00b603bc0618169009216242bf85770b0a0634036829d0a7200042628d7b1b8e11b41504539831a1dfc46982a111ba14e411a846d1bbd250e74882351bcd234e6be82351b351dfe6f182351cfd0a761d3857f0aee189407d866f0e4e17fc2ef845f0d260b9414e877f1b2a175c964477f91a6062c0c6816d0baa211a14ec5770afe177c73d877f1b3103be0b48049128603bc02b805b00ba112414e81270afe161429e8129043608c4001429d81f6017402b89de81df250c0b48049024e15fc2c2807901de02fc523844908fe14f4094821b000608c414e8e0a948f4bf41dc818f075e06440f7822b004a0b04518c6090d45250e0b48049146201e44ae81ef128528c6093857f0b0a015c02d805d089203ec39285450006))) (q (q (ReplayFast.packedGroup 6 0xe941dc825693c70ecc1d28322817302e401249df81fe009227dc5990e810bc617884fa80df01bc442499986460c94021820a932719fc5da498b85de00924c1c4a707e62e524bcd063000208d480b4257a49e095c1df497787da0fa4578495d807e07ea4abc2f1077d254e918840e92870104225494180b6089a424c5af109124f61fe83be927700fc4f1411987ba046249ac1310b8206f2491c1130a3d1c6e21e851e844b183c38b8225069d1c5e38b871b0c1d2466252890d8fca1f22409c3f120f909c632682708e030f34380405180a2204a485c3f9241d24260ed92d0837717040dd427b87c609ea482c3c9200d066e015819a920300c455348f9809a3e3a475c3cd11311c4e1ef87128b130f442c448e380aa28f2442c0311109237602c8db491a70f8478a41198b5e046213ec03f04f9234611c8a3a916b0fe443a44b787ae06c2188c311096d0c560238314915b0f6494148a5890a3e2a30ec0470c39227e1fc8aaa9133167c96e488b8b3e4e9496e485f8b8e1782424d22b036601f4082482381422f1a3d7ccd919ae162a006c07b005200323c9c5c1025a06f22b6c48b0b2e15b23bfc56f0af21dce37f90f08e8b050c1fe834c8e271be422e46dd87b20fe486a45cfa46a0a822d9c3db1ff60c8a2c4c5a1034916162d981b28a731a3c3a144c58b7e13bc91b8530897f00f40d493690e2512de07086dc888f18c413f820a875f49cc3d484b6855712143f5429d80b2037c0be815c84e3035c15585ce82d30cbc0e440fb89561a42077c1cf18c901260dc8ac8804f03ec02480270772062c1d7818d02d209c402e805b00d60aec077842f11aa21cc25f829d263a27a453681cd159103be013816904e201740778e671a0e392c45b84c31cf503be1d783b9004e05a4138805b057601ac02c805d009203bc45b8dff19f6376c6ad84bf052605b44f440ef8afe161429e83af07720aec02484471cc203bc6b185291665111e013846b08ee33fc7368873098e39d2138c463088e022497e80cb04e24a442628e671cc211c472144c5898a392c2358e46898b119c2328e7a897f362c6cc84671b2105a62238049031e15fc2bb8191031a12fc04480cb0bbe05a41508ce91b2a1314012842912ee262a262c18d0542360467483af03de4b5c4a982931af905a6223818f031606440c68077098a009421488cd11f624d40e88168898b0ebc0f792d7123223e46be8ce90526360225fc3b90afe0ebc2c2818d00ba01b402d805900d60aec29e8b2f159a35546a8829319cd0a7602e829c88a30294348444982563532223c00f006a0222077c0ef1c0d05a66ca81691b210ed6019862325c10a767018e1700ae4baa14bc1dd03ae26fa09ac1d1139104a630b843681df378c1498d02814f00fc26240498092009a03ac047052d01be3b1932e809306340378075054201243ba81ef00b625743c988d4809301bc0c68075054203bc053838b009204d414e821b0252377c6f3846b08ce378c45b8dda82530ebc053838b01de012409a829d00ea0a6c32883b5069e01bc1d382331ba20cc420a840b187501d607780a7071601bc024857f0aee01d409a829d090e12142ef85890aee032403b806d096a222a03ac0a700b6118c03781290afe15dc0678074825301241d383af082903be053806f009206340778ed91c7604a422382a10892389c06784c11c551126214807314d5111e719805b03de257471184751c5d04a676c86250caa08b43378cf9090e11fc4ab8e2a81df01240778cf901f7015c07d40ef8092029c1c581351c661894037857f0aee033c094887d01de118c03682e500e904a671584c71c7503be06480cf0c4a21f462c848525c5029e053806b014e017402d80570092114407788490252111c2658df304763a8a094ce33025237e2077c0a700ba015c228804901de33e471384cb1c7503be2bf80ef014e01742c28449090e0a6c328854500de0634150805700b612fc678823719e91146339806f075e063405380570772016c15d805d01de15fc2c286a708a2193c2a2853900da0a8229cc0a700b6015c4248449116e017402484bf1c66389c2348e22897f029c02e805b01de01bc0c684470a72113c0dc816b13c111261d780a700ae0ee402d82bb00ba003c02480d1098a11243a284bf11691d166f18e2b046e381a262c6310502082a053c06f075e01241d384110afe15dc0448035014e01e423180cb00eb17740c588ad0f0201d2053c089006a234497e8745031e0644262802503de029c22444c5811201bc1d78049074e10440c68429019601dc15084c5089e062c2bb87730efe496c3c0c781039e075c477478191be07444bd477f91d6073c4bc47738aee063403a925b1215131602484c51c4d03be037818f0322016404480350e8a03bc22481ef2776257401284290ee610a402c818f0afe16140c6853b02b11dce0c6807711c503be02c8089006a063c0c6877302b2055c03c871d01dd1dce02c8089006a234497e80a780ee19ba03ac18b031a240c46481dd121901be3b98075014e01640c7818d00de07bc9dd86551db225746d3936f0536368c6c58643065a118c23f80ef1b3236440ac8db50a4e058c50e8d1e814f01d43b980a700921dfc037c06f1af91dfe1c58037031e0e9c0c583af0aee0ed42c281ef00b619544ae936f06a21c8419185190245) (ReplayFast.packedGroup 6 0x22824e0c1d103aa227221fc9c113aa076c52c41078dfe10fc083851c946b31742ac8a3493db27b42ac855516bd27b64f8855313d927060e881d5138116162c28f451ec20a547a5458595aa161487d41a5879a0692753c14b272d39e62de8ad28f0317343c04aa7879a39e24cfc387154d240e2a68553133d078607f81e08f031e0448181dd11913a8e2de85b91629250e330860e808301041a544b18962250a140c3db062e0a0274fc5810ae6147274ac3df08713a4662f855318e13a2e91a8e8787560e841914e83893a3b32142c1ed050939fe2da84389cf70f4c97d4e7987a22e9249ec18d12790a160f882849ceb16442c78c609ce318c434c41e189f20782736c0e706921b8431983269ccf164c2c78c6e9cc32af42aa89d29cbb15546384aaf8b2a16442c78aae9cab0fcc5ea430f87b60c3a728c3cd05aa222a379c3df0de610e2723c09f004933162fe860b0d310bbe3188b2083c30bbc0f04abb8b2616542c88ab293bf33148004107820e00924eec5930b2a163c55d4945807a277a14bc297128a2a6a14bc1d703ba298a09ac297026a0a5c4ee81db14bd0a5e0ef8296826b075409a462f8c5e0d224a1c62f12852b1e01b89df00f10b3e1678ac69c8704f46654e3b822e06f2194c3b3074a0ca271bc2ef01fe03a2030c05f00c2332a4c5d24f13160efa14cc2990526407a56ac299052644aa2c2c29f22dd028e0518584958f2b2c57082c915ad0b3e1678ac905962b1a167c2cf05aa2b52719c001240208d488f452f8b7214ba717cd5f26c224d2715c5c102620702471c5ad11c53366045868119b223aa713c3ed162d226604586811131388e77a81951f31383e1648e0e9c3f4a8491191d89c2f1f0c1344e138512010c86c4e0f84920a8a705c1f705ae3e123abc7572001381e52a8b17039a2b0a701c6e308bd301e0fb8c069bff3da475d81ac986f483435b9208969b30dc5a68b4106b62d626fcc233000137ce34686f508b9309660f8a1f0a9630926f7c1870312299a6f5c5ad0a31379e5e581f7166909ee13d80049bc706d418f828291271b8c4494ab981e22ae26efcf1b250a11720bcc1790379376e1ec90aa9baf0bac4494dd387820c2236fc65d0dbd374607a89749b9b0fc4628475584920f1c3aa400587ae00126e4c3cb0e81371e2e5858a9b8b316c962812085f71f0c3aa82fb04d136de38e872c9327264c65086811781264e33e899291730f8c45c495386b6254a6dac3e3077d36ce35b902a9b5f19cc6d6c6310d21224e1e488931abd36ae9b089049b470f548444d9f879203c46ad89049b3703ac1824d998a36147437d834a957303d455c453987c614e26cac5ad1f7936463508bf6912703dc449419d884206721f4c3e918a11a2e2d8868a9b171bdc3964d8787b2117a345c68b0dea116a04cc5b10e86117c343868b01313606329860e91c71bdc22d415587fa055244cd239143a22621cfc7bd073d067602a819d11c5341e683878c996b0d6c6284745a556050c65a87449afb0a0c6bdc631055135e611182ba9ae70bcc1df4d6f850a00fc6b5c62b04190aa601c820c854b0aa41cb82a49acf1c740a5870d062615026b1c62b050d357e1e4859b01ee068a49ac3f11269192e023864a9ab71e343de8304986f356c5fd8367186d356e1ae8361180d224e93183088b1316841e888930b1135561448285007e1582662ccc520791bb601f803d06410c6e1ef831b08291ba61ef838e8bd71bb42f586e89aa30f0c1344d4f878609b26a6c3df133210e26a0c32500860c8a69ec99908b9348e1ef87030b5a10e2519c44f20ad042e1ee810a940f348c01c83208217042c5038bc6944f289c61b8a3306ca2d6269cc3651f6534d631686929a6344fc84982671dc934b687783369a470c84681820a9a4318c43494d1f89e216ac21e851882a305440a680249a37345c03282ba92af1ce44ab4d1785820aec32d936e9a1f16c4578431b86364a82685c7971a0f1e1c0bd4a079a06281c1904a478dc6291a681c3210c6a0c9249ec2ed127933fe37c92a099f709244c14cf986460efc0fa824704d133d62ce867d0e8126661918631133105e63cb878702f133c63f284a499df28741364ced8b92072a674c3f92469339e2d584b282ab17240aa81ca93071a844c14ce1848243f2449c791112532d665a835099bf0fcc58b4cdb8b0615d428d4cd98f1e1f1c135431b8636316a669c59b19a5335e2cd83c519a703cc0d14cc5846a40520a3c14724390c3e1d9830f05090a0614081b4861b0f6c1868cc48897112c4278041050528c63018a30999f196c35246f1802e089a27bc3d124810bc627b87150de20bc2665c2ed0699224e4498740998b09cc1df4cc1838e017c91a4cbfa0263c7c14f902e997b01640ab4cb58cbe01841154c7d84823ff262cc2c10576196c5d4c05b26dd2e568b7916b0d5e45b2599c127038d2cbe007822695eb48f410f822700ca1502112c2ed040622a439c8224944f289c1b683631699289e513836113e92bc61ef8fbe959b0f141e18a7e844b0bb445483fb0e760892553c6ff14db044c1934a6b8c9e183a523c1f50645290e0f9898a8dfb1cec12983be84070f6c10186fd064500260a08008947b19fc1248268947704ec87440bb831e0bbc92140b9817602e250ec7c70f1d01be36b806e858b4dbc16249e98766)) (q (ReplayFast.packedGroup 6 0x7e45b182d7174a0a1c0528c6709c2032c365919e83f3079c54c84bf0d4e189431581f905ae08f45d28287014a319c27080cb000107e60f38a99097e1a9c31486250c561c9439081f9064e2e942d98c0906ba30e438e8c730a9215346378ee518ed0c9e3158629097e1c8439286250d4e2a640f381f9064e30240fb835d212a30e4233871d10ae425a193c7250e4218ac74389e3064e079c54c84bf0d4e18a4312866d006e2e6c03c899f18de2ee42a98c671e2a31da5dcc681086245325cdc05700ba016402d82bb19962f7461c821321ee119c87a41f9a13645b48b886c905fe458460485b301962e941338eea83cf2a640fc81e717892d8e89a913b1736119c5d6913683cf079c54c86250c561c9414380cb05b62d8c5cdd13f0d9244e20f3c0cf0e4a189431484bf153207e45e281e701922e6c2f28bb906ce0d843a98c291ec2313a5dcc753194213848c2849d1de12d8e1b38361185a3d846294b518cda1faa0fcc2db153212fc31486250c561c943908b5116c607e45cd868117821d4c5dc4bc19dea3b9464c4bb99952339c6504b9b819e03242f282b91782467c205906483f312fc31486250c221c9439081f922da453489f84670466456487f87639f92215a0fcc1f903ee1a041338b9b0d9245a48a3843b0ec617aa5cdcb9b176b032c7734b9b8876203443c85eb01963bba5b1c2db16c62e6c84f90950d92119c0009097175b01749534b9b973642fc2388b8c97371b245c6c0cf00012d8e856840b20112d4654c86290c4a18ac392872116a23ef4205900320120b6c28190ed2146097406780c90bca0ae43a9899296a31c8439286250c5212fc16d8b510c56102c5b19029019e2ebc364906e96c72d8c812850320612d8e0678b6308e2140c8344b63a09a099c36480c91df52d465a88b8d019e2d8c364847123152e368a1850322692d8e8d1850323092d468d3913b04ce1b2477980cd23392a6625f86a70c521894315866d0e4a1c848ec871311c62964345845b0b4e2a6416d8b5116c61d4c5c6836720c52e365488c170116138421886811e024704066914c96c72d8c3a98c1e96c70d9c0fb90b10d021d4c64b4b5196a21d4c5dc4b5196a21d4c5da4b5196a20d9c3a98b9096a310c427084ed23092a6654c8b8d173e2e8c5ce8553086247348c382ff21752a6616b8a99180631b46308a9d03ee1a0487085d719b12a6654c8681180231940fb84e5244d2a6654c8431180231940fb855321c12a668e490bf0aa6301a25fc6a70c4a18ac33687211f322d8c62e8b5123b21c4c4718a5908ba1a2c54c8bff18ae2e6c62a80f703ee022c3408f91097e3b7a5b1cf990c4a19b43908bad16ca116c2d3875316c52eb639087250cda18ac31286291f323ecc3a98367192a238c52c845b0b4e32245d6906383ee3ef685a90a70a0642b27d9cc950e2630527ccc6a70cda3e3e3a78c5e9ec30bb410145a58b4a3dd2756d18f0e7e462a641cfb3234d2e3e265918c8d4f1c84392866d0c5618943148f610d4e2e3a60cc5a30a312ebe000920322c208cc358911f1db248125c7cb8f175d304e0fb836b21252ebe7668dbb0bca324420c8dbb1d9a3e645d780c905723e3c6418c1309c63ab25c7cc19171d2f0627284e119412e3e7cc8ecd1b76179420c8f8f01920ae45e084e50002480c8de919d240e3c2c17f849d04ce2e3a60ccdbb0bca3e6476684191f1e032415c8bc109ca00046108c19178930862eb906497832f046148ca103ee13840004c198d0207dc60c8ef519ce30a42a98c209f173ef41198f8aa02b0b8c20c50138b0215cc28c4ffb8b8a434a7b4d01321d91a9e31486250e4a1a9c6dd82b901921062673c5ab0a32160467380cd09751a9e3928f690d4d3e661728f989ed319fc33e841905ca2eda353cf691ec21894315866d0bee1c9432886a71ff5404e8d782332261401e8c5823322213ff602d822a8d4f01ac6dd841905c613cc3538ffd200e08cc8cf86bd2359401e00086bd21d53ff689786bd22453fee6dd85e50e9a29546518c9309c2467c0bb90649f931c743884f699ec2189431587251f9243848d38233047a44a47b4916c9f933d8431587250e423ecc7de823d04663e2c7b4873f22e13ef639f90e49f671cfc8d54f8b8e7e44b27b4c05b05c613ca7b0c6290c4a18ac33685f70e4a1c843288f611ed23bd47c54f9987aa3f227c5cf8b1ec13da67b48f8b8e9a2dea7b4cf8b16ce2db47728f6916ea10c45a2867d0dca475a7c5cf8b16cd3e3e1e98e8708293e2e20c8ee51f1e2dd42188f8b0aae27da7c7c9ef16d2155c17282e316461a9c598867f0d4248627c5d1cd0e7e47227b0c7210c4a3d827b4ce8718813b962d18ee49ec33b345be4b298d022ca27a2d2f70bd53cde0d08f2f905e176a78fc44f23d53c5631286291deb13a42d2933f0bb93b9628c85790bc13b361ec845c9d7f163c2dc8975276a176a27bc4f71d6f4d840de4eb1920a4d843c94ead83ee0002715c66b0911260e05589829be70f240d149eb8452089c2fa89ea8503062c186857505012a9e1e28aa694b30f8c6f94a3b87e238aa4eac3d7260904060808a3a9217168c42f490987aa242a1dcc3c912110e9e1dc80270cf60e9c14449c187de4242183c3c7060d0ade1f090e280bf017c15b481b883e206a445c3cd1115232611f8231224122864e088c903b6) (q (ReplayFast.packedGroup 6 0x19645e88b50976b2ebc1dd83a91ca60c5443880e70cb202947528c171c220a2445b8bb4983306546ce4c17819e30262c3857500ea07fc25c4c07974a3802600cc01180e11d423981ed0e721cec214860f0cb239f474d80cf0d763832603c4630bdb01742f64c0188c601742f68baf08c6017401c842903da250c1068ded17fe3a042388e9297ff07ac17c807902c6107c1dd8587018a032c6868cdd010a01340128ac701a634fc00685051d252ebe0f6862b175d250e39d87390852250a07dc73b0e6e4cf45e88bff0d763a2407d8eae97ff1cec39b8e1501f638225e8c6d30d72386a408c04310212f063698e1c977349845084bb58d823a025d7c73b0e7210a46c042b185621aa25d6cba51c7110de24e8436974b1cec39b82791a412e3619a852d17192e6e5cd8e4f08e639f25cdc47508ee39225c6c29517a1211e09a884716c72d8c0e981cd15412d8e57e81d914cd21164228e0096a338245a7c6bb1d112d0e38c853a960b2c1423684731c892c1673184691c912a6654c846908de393a54cce6b08ea391251acde500aa398a4aec5cf1afd21c639d873903da109c31b860e8faf10a439d873903da1f5c30786390cb23f04422c6bb1cb51fb635d8eae8faf18c431a87d70c821b1c6f847d78d8e3cf475947ad8d7639da3b1cd7f1b0a234467546e78c2e185472f43b58c9a08c447c87d707691a9e353846908de3bf2353cef908ea3c12342c61708d24c422f8c3d7035917be0798d0719a516ce0558cfa8abb071c150453587be169c7df45338b8e0fe40e345238256158c1af8d0a84e308cc13844bf910214a42f7855d0dd621dc422437180b200dc29143558a6a0d52193c8f911fe1dbc3db428b81aa00320ffc277062907e613b895c83cf193497c406783ce1d8c03381f90b6612fc31487250d92033c0fed19108ce46120f3c06703f218ac3648b8d0e4218ac31486a703ce07e40338763097e16cc36481fd03fe0bfc14580cf019217948238efb0bae102c1338ba28517019c39087250c5618a425f81e70b6607e43b186c903fa07fc39f862514b22d0c4f183db01920a2a0ffc0cf238907f6364846703fa033c8f241fd8d920c9c5c6406783f216cc0f384bf0c52189433687250ca207f48c581ff00ce215c7f3871d17521a145a741ffa37211ac06791c083fb07e42d984bf0c4a11c423387630a6507e60fc86510e421c94308866d0c56189431484bf03ce16cc43887ed0f5207f442b871d1752019c5a786e703ce1c8439286110cda18ac3128629097e16cc43887ed0f5207f442b871d169e07e43288ba900ce17dc2f883710d7e07fc35191ac83ff0cbc84781ff226107f651a86c90d962d8c3d681fd228d28d651a8467232e432c0ff91f8946b46e48c5914d217e11ac58291c101963c02438c5b303ce12fc35386290c4a18ac39287210ec607e4438918b229a42fc8eb840905fe0dd40bb904c90e3119c8cb915908122d6a0fcc7630b66079c25f86290c4a18ac39287210d962d8c3d6909522a21cfc17f81f883fb42540fe8bb48f5b119c84b832722b91b9e8c58fe70d0b0cbc88845f18be23f7c7fc81ff1f8917c63658b631fae3eec193c73f064d0dc65b1909f22fe3f4c87f803302de0dc22d9cb510b661c9431286290d4e079c51a91e923261b2c36485f122a916ce39087250c2218ac31286290d4e079c51a84bf08ca2a643d587ad10e221e42d98685019e480a342c7210e4a184431586250c521a9c25f81e7146a119454c87ab10e21eb443c85b30d0a033c8ce46858e421c94308862b0c4a18a435384bf03ce28d42328a990f5621c43d688790b6617c606780c920c20ae4785840b093a2d4a2d9c4650b661a1437385f117491b9e3658b628d0b1b2c8b845f188ca0bfc36591610e7e17ac37384310be21a1413380cb1dd516ce87091a72436480c8b682ff08122ce42d98b1f04c2032c7874a998e421c9431586250c52079c51a84bf15322e6c87091a7243607fe01981fe97372e6c5d2c6cb21352e6e01983b504c62d8c0ff91709533079c312862b019e0324000920303fa3c2a51ad1c90d961b248a480cf23790c9e019850305fe3d140ff41f9968a1c4c5be41e783f2079c25f86a70c4a18ac3908651064e2a645d4871d146a215c8f4873f23d92a667c590e1046644a251ac74f089e31d2193c1f903ce1a9c31486250c561c9439086510e9e0c9c51a90bf200e4eec02d936f1fce1c7463a88570a5246e251ac73f0d621b2c861915123b608cc76c9114864f079c0fc84bf0c561c8423383270e7e1ac43658763219e45748fe82331db244723b1c66d0ca226aa193c4bf08ce189431587250e420c9c8fc87631ed10c9e25f846708e2079c3a7874d03f22a64312862b0a060c9c865823d22b214ce06791e2864f1a9c314872110ae14cc9648c1918e107e639087250cda189431481e7190612fc756846708e219440fc89ab232d07e639f91a3175a466a0f3c1f90c5218940f3832701920ae2193c0cf03f1079e54c81e703f21a9c63380cf097e138454c81e703f20c9c16386a70c521894315866d0ca22ebc000823317360b8406485e518ee28d4610806b04563b8c24e910a97372e9434085e5184231da193c4bf0d4e18a43128725019e032419382b918cd0c9e270919f230a12740648ef083f3079c54c84bf0d4e18a4312862b0e4a) (ReplayFast.packedGroup 6 0x33342578e00860305bc31f800d160a01242ba85830a321b9c19f8e5f0cd2219c35592e701ae35741808507097e34ba180ce5f0b0615d428c83a9076e12fc6978763060238923b1c3bb0762060461489f1018a033c0b98762867f2c140b7863f001a012443d8811067e2014434821924e64ba401680cb19710cfe31f833e90f72b1c399433f843235220b7c00d160a2b1c226857d0aea160c729816f0a323aa4281833f10f612fc29e8d6d0a522dba43dce351d520ea41db8d3f06030c941808b3e82df2b1c58287390e6e18d418f8cdb0e0e0c640b745618c6a0c7c18c8cdb0e0d00365828ac7001a0c7c20d816f10f61584695823b048634946948ba51db2350c3578d4690f72b1c582800d063e106c0b78e25180e08ec1218ddd1c023b643578e5a8ac301245638b05001a0c7c20d816f0c7e336c3fa8505100e4b9c06b856110f630e46ec82390d862eb46fe487b889a15f42c1853b1c82149c653456180922b1c5828039001a0c7c20d856105f205bc31f87f5100e4b9c06b85050486191443d80cf1c4121ee121823b18722b520b7ccdb1ca634fc282816e8c8b05d4293887b103105be6ce8e35075215f41d88575082a17842eb840b18d9003601c8b05158e01241d48575076e160c28c800d1ca63aa419f816f1ada12fc192820d040e18c40ce44bf80720ea42ba817d259e032c0d9416f9c6a140c30f844d075215f41d88583024e14a4600816f0a7a193432284bf1bda3a941b38ed9082231aa19fc61f0092204469f8901100e2034973929d110235b4294833e910300e402483bb075215f41d8857500b230a40c08ded00f2031406580cf03ce13ac91a81b3182e3674292815b06ee211a006cb0500920eec1d8863f0dce003472f8a9901ae35dc4408c291bee033c11c8e1c910300344404a998092205493989011a922044440ce3f0476090c6fb8e1d174a3b6475986af1d79204631083170c62067475d400d960a160c2ba8519089a15f400681270a5214f406786d11c02140c653400d989e220458285830aea146462a800d1022376412180cf1ba9204611d8239019e37f2006cb050e7600346a9823918421abc92e8d74801b00e41dd857d076201641a281811022031406580cf246a305c15d815705f21aa4069800d153233ca006c42103d6015411c8cf71a52361466381730019315628185071aba3774697823b02fa204471248818b0615d428c8881189f2b1c3944c2980b60d0406280cf1a2e2502440c583089a15f458293bb0a7a17a40248c391102301c2818c28980f389472b8243180d220631f86af0d8e22042818e5b1db23802440c881180205b46c44c39a77617a46ac82431842355c3578ed91ae930a62948ca69843355c5d28d70980305bc4404b8d865a149414e4b3b96ca2d7c3728b3a960b2b1c5828e9296a30abc6674b058da21b0c7068ba51d2d2b566ea8ba50d8637c2310c0430c412b2675e831f1a8d2b1e31580490afa0ec4243887d018a173c6d284cb19d51ebe64e819d87760ea40ce47738cd6183a25cc73b0e6e1a42259c5870aea12d405384b2833b032c06782888093067402b8b5108c601243d784b914d61dcc315887d158e119468284cb1d112b1e67e84cb1cb529ae60480e68ee72c143b944b980922d4425c862b0c6e2c1473744b996a21ebc1c58e730092398c01c84630b0e15d410582770972039c5828e6f10fa1acc73b47af96a2067402483b10776015c02d82bb0d521ebc7318d01098e39da3d7c3b107760aec35487af1a0a27662608d148f5f1aa426584c31d1101261d8819d00ae15f402c81cb00b62d441dd83a90f5e032c06789d914d611bc2348d6900920c5445b828880930ec41dd82bb1bba33f47008d8f052608e40244a6b96a2067402b805b00b21ebc06580cf13b20eec00e83a914d635b464e8289116e35742338d6894d7276439d873903da29ac6f68cf30c56183c3278a99899637d2535c9d907620eec15d873b0e7215f41db858303da29ac6868cf70c56183c328864f06ae151468c8b8d1a2929ae4ec873b0e7207b456381b915320a4c14f8e111c3618ac5354ac78e761ce40f68d9d0c56183c32784cb1b492a661d883bb05760ec42be81cb15c927662ba83a903660ec41dd82bb0afa072c6808de11ac233447028d93052606e452e89d9159206540b582391a6638a43f88e6e8f5f01ac0cecb5108c6067421385fb0c062a643378e931cde119c72947739ca61194740419d8776161c0ce877301960314042419d8072118c03c816316a21cec1dd85870e720ea42be83b10aea0edc2c181ed004a034c60087730196031460b82f9158e03a40c0813d140e340c68b82890c1e250445b8a99184239ac7498e0d0f5e393c6848e311bd2193c56a802d00f608dc0f5819c984330846f08cd11a02391469981eb009a107c282800c9843119c6668cfd1bba38046978e2500522e6e03d81eb052608dc0ce477388c600e403c8b510aea160c5cd864b0ee62022600cb5108c6161c2ba838b019e032425c80e717372e6c6008e6b08ca39f2600c47108ce398a5cdce451c9211ac7274b5188c6161c2ba8c01176a2d441c580cf019212e40738b9a96a3118c01c805d00f210a41dd858703da2d4406580c5010a009460b81e113a1305e1dd83a9040e0834318828896a3118c6008bb51736118c6008bb510e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39da034c1ed08522ebc0348e531d4218c44a18ded0072017423e8bff041901a639d8955019e01a2037cb0325d101a6034806f08fa4cca037c0490afa0ec4037847d02d303142e78d8480df01242be83b1047211f4062895c80d3211402481ed00d201bc3f6863112861f5a037c617009218ec70d4069809221a493980691c2a029c663802d0252124c19f406990d249cc02486bb1d5e029c671802d1d361fd49748ac880a71cec39b84b3043a00347318baf1d0215740348e2d001a398c5d78e8100a6392430b80490e7619640b486c70d4a382413b82af19aa37945dc843280d300347318baf1d0201bc6f280690d5e3a2442884ae80df0034731806f1d1a39240b78baf1d021abc351416f975e3a0432081eb0c2e107c21480490e76161c39c83bd0afa15d40f686df0c42183c7478d370cb21b5c44286711d1101be0068e63175e3a04214873b0e7207b431a860f0cb21572029c00d1cc62ebc74084b300de014a0b4c2430476382476c8de480df1cec39b8e7080a71b0c742400d801a12cc029816902de0ac474084b91d1a01bc74284bf0a42335401f820b095e030468284cb0d4749547444521801a12cc029816902de0ac474084b91d1a01bc25f8e850e76148475d83171c5a08ec1218de51c121abc5a88e888a43127474685750e6e160c69b85210a122ecc33f8c9880df01240538631086e382412182391c5a379401c85e90c42305c747806f1a6d15763578e88897f05bc0068e8505623a0425f8cd504ee12ba25fc16f001a3a1412e816905623a0430b804907760ea4043802d093a10cc144880b0ede030c47f8d0489731cec25f8e09086e3a143578e8916a2379411d84b8897f090c25cc41b1c590ac600684b30c5612e4315816f02d2003422680490e761ce40f68e8505623a2425f860f0ca219547478a350aba335405f84cb1a09157630d8433100e4b9c9a68e7c897f05bc0068e8502d218ac25984bf1276335424e899c897f05bc0068e8505623a2435a8e0885631cec31e416f8e7605bc31e816f001a12cc19f855d1d420ac43668e1085630ac425f455d8aba0034259833f0d8a030c356455d801a12cc19f816f07760ea4342855d010e0a2401c925504151a1639d83bb07621a8c354865b057515760298137017e331c11c8cc2897f130c686416f898200340b484b3067e3abc0b78ea5097e1b3470d44bf8c560cfc75784970c36012449d8ce3005a10cc405876f0c5624ec67185870afa15d42c18c9d04ba030c47f8d1282df130400684b3067e1b14757406f85f201ba0b4c00d09661cec39b816f1ca618ac0b4816f1ca60034724873b0d6618f472d44378e761cdc31882790d3105be0068e4900a613042618e5b19fa04dc6ee8239018638020b4c6911cad014e006805309661cec39b81691b5a395a0b4c00d00a639240b486c51ca505a6315800d00a6392439d873903da1acc72d864f1462183a029c00d0966012439d873903da05a40b7862b00a6125c2ae8b5c80a705bc315816900a603ac00684b3009207b421b8cdb0e721cdc38387210e4e0be473e8e8f1c5a1414322443781d61cec39c85750e6e160c2908e8d097e14242ae867d16e505be0b4805301d6003425985750e6e160c0b786350a421a143628e8d0a1210da342ce811d52125c2848b6882df05a400684b302de3a0424b8b6c82df05a436281690c3600340248685127633540b784328d0b05a400684af8d8e38220b4c00d09661cec39b8169043b36b4742416980a603ac00684b3089a012439d873903da336c0b48635095e14145af892d043912be39d87370d223a5a0b4c05301d6336c006844d009205a4332848916be14142848e9c82d3014c0758cdb001a12cc2268049095e1b9c2848b5f09120cfc0b444af81d60ea42ba8087093206d45b48a730a1203dc0798ea9167a27bc1c384ae82df49cc434868480a715d42c1816f063e146402946e79d66029c672455d92521dca25fc7370e7e2d92029c05302de0034259833f1d0a0c7c74687371cfa140c21bcb730cfa2da2219c02d086d0cfe39d87371b59014e0b7831f001a12cc39d8737067e125c029862b0d2205a6315873b0e7207b475981690c1e193c180c4c11d5d05a649685031d2d014e24c849700920c040b48b5f086601242be83b106e2157402980a71b41014e6648cdd00a632ea0b4c00d089a1222029c05302d2130425f8cc3026e338a356c4c31a2112fe2618cb686030c7c006844d00921cdc31083170c620c0475944af9c7e24a439d873907620edc0f6862b0c1e1954328834f1bee3b041988b48867f0034259892900922d74226873b0e7207b4244862b0ee505be00684b31a6e0cfc66d816f16d234ec281841b1a910cfe24b84991a86029c65c416f9a760034226804907521cdc1db81ed19b605bc31a862b1a063524180c489167505be226873b0e7215f42c1816f0a76352c293893116c20876715860e82df34dc39d84c124ba351a006c049160a00340b7863f06020c7c19f861725aa086443386ab25ce035c68e84af1a964eec6928055039208740f3832d051e149435686b71a8d12be226857d0b061c24293853b16f10cfe18086350e721cdc582831f19b61c1c18c83a9009200346978e2502ea0be40b7863f0aea363c915833f1cae4cf443592b308160dd219fcd8f1c4a0ea41d880a7174a) (ReplayFast.packedGroup 6 0xcb414789ea80af01ec01c829311a2203c3db81b90fb63f8c363836f2392461c5e784071449014601c866503da11340ce91bd0912249c0e48057017e01e477e9049054206dc0578009004a3f8c26080d3239604dc8868051230e04cc76e8a7102de2f1c10341c9833a3d5426191bc833b033c8a480cb1dfa03147aa84cb239601ec02790490c7e00e40ce807700da13ac0e481e3221a234440787bb03721f847f186c708a6472429290d9088e23740ad8ec3035a211a0f1ce4b1c9e196c40f86310d8e47220e4cf551c96393c0db880f24aa443432d881e833b3d5482482a1036e203c886865b00b62ea403c8143045d05be0b791490da646f20b7c279019e472436291bc82d31264431411382263ed4295905e822714a42938fb8820f041c7bb85031efd041e283850520a103ee2618f2a815b14b456740759fd206e47ad406982c63d7c03d906d1e2e3fb402580ad0ef21e8c0f181e5032a101c7d481832349014e02d8f5f00d201e401b8053074206b2034cf0d20da45ac5e3807100d20adc10390df047a469409981811f52065c7f64069874a093c0d68dff0306437c11e91a480a7016c7868f5f20da45ac01c803721be3ea40d6823d032e0e948d28fed0682345a024c0332761011e2d38d86801b1ce439d8049001a109c31b8871008e041c73e81131c5a014c27e884f181238240348e8100ea4bc45a740758a8637941218e6326f61aec74786571d1101a60838047001a014c27e884f181238240898e2d1cfa21c40248baf0ca219547318e8f0ab63792029c107008e044c7168e7d001a21c431c864b05f201242be83b1076e160c0298e81175e194432a8e631d1e14ec1a78c010c8a359414e8d3680a7041c02381131c5a39f400688710092014c18f8d3702ea01a474486590cb6195c7318a3510323a3a034c047020e39f40898e2d00a60c7c69b8175001a21c431c864b05f218dc024869d00d2382412180fb139a21aa034c047020e003403a86af1d09014e0838047022638b473e800d10e218e432582f900923a3430a80531d1205a479e86af048601a47424169808e041c024800d10e2192c17c8e7d1d1a18541d48113076e0c94716863910d2219c43b92e70dd61b5c747865d0cbe398c6f28a35180208ec0e481e7171a3592089c047020e39f4006864b05f221c431b80490aea160c18c86211d1a147469b884f0a0e302470481131d0218545a780538cb2196c32b8e63146a014c7474113801a192c18c86370c4215d42c1851d101219ac4384107801a0c5445b819c80d301d47044047808e003403488710cae1974083811300ea2f42089c3011ce501a60348113008e199410e800c80d3044c00686370aea160c20d80688227011c269800d0c6e109c39d8739109e302408992f117a1044e269800d109e30240238bd109a600344278c09008e044c3698e0c8227003431b88710cae134c4278c09008e199408981ff02d20c7c310872e8227003431b854310e2195c269884f1812011c32582f9009205bc08941ff801a18dc2a184d3109e302402380490a0e2f040b7c41b0da638146fe8dd502de38820b4c6d31a51044e5e086150da638146ea8e2100aa014e36b934d26021baa023c107001a21c43258637062a15f41d885750b060abc02384851d4239bc74980a700ea3374029841b0c420a04754851d1a7e141c08986571d5614ec2938c19156d044e70886c11d49014e0068047090a041c75080751c223a4c1578e6f10e218dc21380490e761ce471a82b11bda4bc40294047855e134c00688710c96011c4048a6b02d209dc15e811300f2015c34281fe857b0ea41db86ff06490ac611b937b09823aac32b8ea482d3003440480e70c6e160c20d8168855f00342178479176909de7378e050c9e1b0473b4107801a0c5433d83bb0752041c1448277017e1a1213bc00d062a19ec1dd83a9020e0a2413b80bf03fd09de00683150cf60eec1d48107051209dc1578e7684ef003418a847904ed0abe083867b001a0c541dd83a9051200341578479098e02fc68042af801a0c5413bc0a501cd07fe26189d8820f00342698c09109e07fc535864b084e0eec2c385750b0607b4061806d010a041a10ed2bd0c9505be11d937a82d3188462540698c421472029c4c11d4900360068069175e05a4702805309a612cc366833f1ce505a6034800d175e014c26984b30e7610dc73986b3043901a6029800d00d239bc13b86c51ce501a6034816902de09dc39d89551d5d09de02984d309660cfa0b7c6b900a505a6034842900a6134c25980490e760eec39c83b10aea160c0f68ea11ca6029c318843719ba250c3078e11093237b432c8ea5057a0a545f08b3108aa01dc11b8e9317d2284c71a854b02de14645f340698852014c26984b30e761ce42ba858303da01a40b48e531d4a125c32c860f0c6a3aa474985190a063a4c269857d0aea36742ef85d5192d05a6362805280d31acc029c00d00a601a433d82770f5e39bc0b486b5009215f41d8847d0db603142e78da484ef014c361806882df1ce439b856082d301242be83b108fa033c0b44069801a01a47228e73174a38140b78e6f0f5a0bbc12e80a719a200b40b78e6f0c2e2e947028049067e124c094880b24e61dbc43488ff1a0204dc6f08239142105be5d2863102dd087631e8e7682df3814243887d0d7e)) (q (ReplayFast.packedGroup 6 0x14ec2b0854724061ac49024575832e137c4db456da1e608d489e45619262257c0fb8948895f23dc46389690b7612ba0e4c555039109de05b82768abb126424b8ece8a1318242fd85090d29156e8238e8320c9150e1e688988a4716f448945218d021c02284c5b10d2510461eb84108a0f165425744bf89be045a25ccf2f1abd0e3e07b838e895f076c25744b381ea148a257c5db105e0ee208bc1170bb512261f98eb089030d940fb82eb1b3d05ee078817a88e7084c897446d801a207a229c6ff12450cfe05190d1067d10de6af883b0a1d10ce3728f7e883b434434a440989b248921dbc6951e650ec62189046873f1bdc6f5438f820e3dea1bac0cf09110dce1cf830485170f4c145433f8d2a47620dac3e503690cf637c832587be0c92052c42b084e1a3c052926a86730fe462041fda492068a03ac0750672242444e81fd11dd0ce603a8339117e0764484897a867307740ed8909115d0a2e1fc838e83fb077c46f41c983b603cc79b41978bca065c30185fb09d619ba0cbc429084e002c27584888017002c4c740f982263eda00ec23f0462449a00ac1c922a9002e00e801508c601e414586030bf64bbc0fe800b01f211bc233828b0bf60054213904b019e03140658dbb22963d5c77f818103060e0c7f28f9f041a065c85e428187f228020fec1fd130103e614080f88527456484b82671dd103e614581fd0852109c46a80f9084e10a48db8e4508c6180c2fd801d002a033c06280cb228a3d4c77c8079067242dc106881f221208e4149892112360e0c73d4339884e10a48a28603003a08fc240826112421e9c48b86ab07aa234413a936f221103e6231801d002a01e4214800b08ea39bc21388d50516180c2fd801d002a03e48ca8339019e455c11e82372192207c88c43398852002c23a8e6f084e235414581fd0c0617ec00e80150672432406780c522ae3d74490820d103e1fcc88c829312350ce6214800b08ea03e414581fd067244643018429003a033c06591571e0e248411582610cf2245a07cc00b08ea0a2c2318429019e455c2149059018a032c07c8f5c8673002c23a828b03fa10a419c87ab0fb60cf48ab80cb018a3c1c7ae826114050cf6067828a867310a4005847505160ce40679156867310a438580cb1e0d0a2e005842905020a2c233847508e2478207cc4291e0e01ec01685fb083a007400a807906de04cc7f58fa501f2012c06a8195032e1dec864874b041a2f1c44b43198812102c81341fd83fa002c0678281063211d4233842922ae103482c43198852109c18c846f228a10348224319a296103482543178b8e2622158d15708ea45120fec00b03fa11d4214846708e247841589191081641520fec429084e002c14582b103fa102c18b846b20890ac600a801d08c6002c214842706de04cc39387250a82147c2f282b0862f102c823428b8852109c14591b708ee46ca145c46f08d646fa0fec429084e07f4235918284170ffc55541eb8ade48aa046d1cb09963d5203ac8a111cd00a68ec87068017118c30185fb0cde0234005800d002a007430185fb0852109c46a881f00ea07ac8e3910d047200a20f5c015003a118c213807506320314065800b001a17ec301842911aa207c04680790416083441182f902c6107423491271e1a3d7c0f580550c9a0ce411b91a50302106c18b8fed242a3ea4284828a86733d7c03d906d119a203c0ca828f9e2e05f47d44075802a002c006801d0bf6180c213842911aa207c046846300f2082c1068823236a479c88b8473047219048ef88cd0196031478290571eb6065403d8fa3101e05f403a408d8852109c1408339236a45548f380cf08e6477a029cf4b099645ba005c4630c0617ec2148053001619bc8f3400b8852014c8638427236a00cc00a801d08c601e40b1860308e6477c06580cf018a3c148aa90571eb60984240807b0f4e1eac355876f11a2023488b819526de08ac7d1832d051e05f40058fe880a7109c029828106730c64067916b00d311a48a4405388c6180c2fd866f002a0074231807902c6180c21484270632032c062805300d211a435390bb20923d54015807b04c212043d387ab0d561dbc468808d221a3b749b7822b02fa0cb4147800b1fc501a6301801d084e471c86f8f0d20da3d7c019807b04c21c2c1da87ab224e1dbc3ed936f04560234955828f1a4e23ea029c015003a118c2138319018a032c16380790c060ce486f8f0d20da08c411e9127234a4dbc115818125560df414780530f0201a219cc469047e42ea18cc319237a11a4900431988da11948e34301936e0b763a689bc857b12b492f42b1920626b42a489a2855f1d4c4c0428188c617ec301866e84ef0ffc91a422f898241fa10ec7bf093d081e3c688370a1907fe1e9841683cb126c82641e38f2215b20e4d1730a5a3f3a0cec33d067105be3398677058102b62fa932480af03d40788a7480a3016c09940298c7e00e4028846308da46f406580cf018a3bf48a490491eaa015c88680ad230e101c01482ef040e082c8e485f504ca2ea47618b1e815b016c7aa9049089a0dbc2f48fe3191a473c2a081b9015900a612e803900b601e47aa807b209245241ac840700523f8c64681b915960f5433c8275128100a682484070072016c03c816306e23e7476e8029011a1dc43b692b30fb20dd41b982dd05f2) (ReplayFast.packedGroup 6 0x3643a6894a8faf0084009811b03da232c48e88a3126603c43eb87d99ee6098c7b74057804e493c85783d301b2015c1e983d70d251f5e46581db11451c1e06c90af0d271c1c34988d68e0f1f5c0108013023607b438388bd126623b40788e0a8faf233c4a581db114d1d8e845823921bd1c1e38381db0e9a23c2383c74d11811a4e4b081db11551626858913f04c23bda02bc0570c1617f42c487630c1617f40f782310d2640722c4c1ed0c1617f4349900c80af0f5c1e98915126e24744658013004207b406c89330e0e046c451805701e23dcc7b78f7d1ef60984662854f0b1216ac49786e324651c1e30585fd03da0e24349903f201a1e8c38347638d2640b2383c2ff0b1118361fc83d9249d036606c801300361146380807888670d2c28d40578bfa183438389371256247402b8432850b0a1422882828ec303c4472472f92fa1d3c4dc40d98e5e0364504891e8e5f0364397838912f91cbe30285fd03de07b403b866f0856155e06785e481b31d3c06c89b8895b1b8c184441d81e603d446b439b8b8204b439740d98b4e03641f291d90bca06cc25691d90c1617f420e41618312170c3b0412390420e6c7c140d992ca004c01080d902361f640b08557024626922abc5a70ec61f5c2ab854b1eea179427589848faf1d8c2d38f750bca22ec275854911611d8e46180f7039a3dea0b0c0210026036408d81230fb206dc4b285a70036226c47280f502c23dd44748159025a3daa091c5a70dee1474091819882c3155c2a588e111d213ac92d41238246238c37b84ab0a3d048e30585fd1b2a238c1f1869481b303641c087d681b3169c7ba89af0b4e3dd442f812307121814306871f0042006c0b087d90bc24a242bf85e512ca1cdc0f881ed0ec603641f1924f08020b8406582828ec71d8c3ed90730a5a3eda3edc4eb089e0a823b1cfe920ae04c44b581cf11b103660f6801b0b4e3dd4302928901b2179408984e909d60a843b18549128e07dc49540d981b2210c86347d98b4e217c48741238c0a004c00d80210c1a058438f81851b16048a3ebc6050bfa07bc0f685e509d6033c337842b12711c360a5870c8ec3122c3b047bb8dee48ca3dcc5a710bd1ede81d85d320711ebe0c5873707ca493a3d6c67f12c51eae33f88c08f471e5c806826120591e5e13382651ffd1e061ad8dd68ef71364859477987820b6c1b3840e8ee7114c073899e8ec7168c37b845b0cba3b847724017802e003c3b147718b8e21723b6c3ff016e070a3b1c5c7001202cc0e2473b87ae16a46e1873b24551d2e91a8cc10c751cfe27c814f0a7d1cee29986df11691ce617d8dc88de725d437987928403093c1004519849e0abc1708201857649341008282808b147402285188e5f074c1f687179a1606f221bc59b086d1c0627585e4886f03dc21b46f3906e1e5a13fc27304fe0efa376cb7d0e9e2d6a373c02d27611b7e03e803d00151ab691a86a7874206ca351c3df0df234f2348c5a70b8e0f949158dc3258a21d40e3807d00151a3e1f188b914b249d434485fa8093188c28280488d0b018c94d467385721874000467189de16e4298465d90aa3cea248c5bd1c76176a040c67501021242005c00b149d195e00586f28c97002c52146458016262a320c00b1289054600581508013002c00440998016026205cc00b0171095e00582568c7b002c4f442258016089231dc00b109118de00587168c43002c961461580164a2a082c00b0209183e00591b080bf002c02f460980164bfa301c00b25e1049600581248bf7002c3074025801600922efc05d0f71175601d844489e713cc1a88226875f037c0be8037075d173e2558ee08b0f3cb429e45838caa2ea22bac755100115b63508bf481c7038c92383a12455068607981a080c3002c1fd824f05da22a405d8191074e1bb401280611af10c861d983a5064109ae0fb826a8ac3002c04b8e468a77002c04d88868a47002c01b80250126046a284c5090a462dc42a78b6e8a4715542a58b768a1327c44fa854713e5080600586310401126e008931e892f142424d8f0b092e3bf224dc49b093a46f2284d2031e1e12648e44297977a155450640ef852e2c2c0778ab0895f12bc0e881d714f512be52d81dd15ad10b629690568853060439843b7816e4aaa16ec83710410abe12782e10581065e1ff8f34814b172413b400b8016065c4db400b80160aba03ac4c120d5002e00582e5215e0294005819700ea002c17286090bf6028492990d10be21a442af8621050d0a660548298822f1a4414340a58016065c4db82dd014a15d41db82e50a462674489924b215e376c2c889a9118e25c42aa81170ac50ede484800a8603408483f829f1e550a6614c8cbe857b0284141400b832e26dc15e88f7060210a400584d324960edc46389a90aaa165425743b786021c4c2848af0857b18242fd83010b6a0edc18085b51e66002c15e83008857214c215823d047e08c4881442b8ada08cc67044299b7e002a213c2d722f9002e0058077085a109c0cb89b724a6231c0ed88f6884f065c4db84df085a109c518842920aa419c26580bf1e49109e2158427096a142415c442d885a18242fd86950aea28c461b8575085a1b0c51886b124150c060cb8300885b065c1808197136e15d42148c9d000218242fd8695146210b49258f330e263b342b787211352))) (q (q (ReplayFast.packedGroup 6 0x37c40a860f24e603ea018c02f20a614140b4864f20fe00d4810877720be193403e89951f7201d401880c50a2d01d63bb905f00720dbc243807482d31ddc82f92c7090e41ac2618f2b01861b5481940fb8dce3b42018d04302ea41ac01a9021006240cc11b84190bca261a018c02f20a61414018807d03f20e2c2ae8434800f410c01a90210eee417c3268c9d05520f6c03e802f20a636a418f90810a0630047dc829d11ba001c49e407d805e414c231907308ce1fac82f404ba04241fc180879e806b00bc829807d1f0200c432a8da70522404401a8ed100963cac03d80fb20d612640b490331db241fc0cd809104ce036c3ba847f0d4d066e3b7880b0d66066c06d84630ee905a67958ed120d600bc829849904c223fc3b7880b033611c483940fb890e0a6c06d80cf206603ec82f84530d6a41fa07dc02f20a61c1c110404b80b619541168137206641fc025906b090e0a6c23d404b898203ea01ac0cb017e3cac02d906b006a012c07dc88320bd012e7dc804b005e414c6d382912022188c32a8ba9065a01f47c0844d08ca41cc089881a806b00d401790531b4e0a4480886551752016c03e8f81051a410c554905f08ca41cc3b2823d2066132c76c907e80fb19540f7802f1b4e36a403e852500b62ea401b885720e61d7c1fd811301be05f446e8347004a017c91a82550af215bc2bd83bf010a06a4291831d259d01f603e80fb090e014207dd06b00fa014423f905f045e03ea03ec1ef00b600dc3af807d06e2037c243847f004a02c483580fb20bd01f602d875f0caa2ea41fd8da70522404401b904303de00bc829825906a20bcc01282f508c6121c23f906b20be130c795822d00fa40cc768823d02d10bd601b81ef00b619545d482f3004a1d7c6d38291202241cc017905301620bd4385844d08ce15045b08c0f03ee2eaa017c02f064e41e2017c02f090641ac23c905f09863cac06183748c334c4482f4479855611e40179078814f029c36d451789963caa1bac6d3206500be01785170cca1ca206ac05d0c8d00be8398761202200bc82f832720f218fc1ba86190e7e40cc7c080d5208618e43f0886d0cd208d48108ed920fe1ae4357906b116e036a31cc32720f218fc01d873f2066035c7dc836f0906030c2efc0fb20d50356120870e805f41cc3b090111f020c9c83c873f206600ec1ba8479005e410c120870f0c72177a017c05d01923b440618f2b00f601e430c802f03d20dbc7dc80d500961c4411a8759a6664082388c92507021d643888869142240821bac32720f211bc23b905f20d622dc229837501b51e5e067906a8ec31cfc819838b01b60c9c83c87610efb1b1483547618e7e033c819422f826e08ba39fc3270da241e2385d33320bd1b6e36380da8d4f132c82f4647a0be130c835447b8d6a036a193c2ab20be121431486a710fa41fa14cc32720be0a6482982ab20f21c34193905f0532414c155864685330a6423d906a85330a64795832720be1b0483f8a1508fe1b6a23dc2991e560c9c82f847b0c8f114c83c86bb20fd0a66193905f00ba0a6483586d3110641e214cc29901963b4214cc04d0c460c9c82f823104c21c2c03d87a705321aac24c864720d6114c83f470d8da641aa383c46720e50c9e36a832720d51b6e3699078864f193411880cb018a3b447958261005623e419383b50f6a124c82987a9114a1fe483c46a78982132c83580c51e551a963b2907280ab193402a83af0f6a20549d68b8d03cd131e2a0811316c10dd6357907e855b19941ba847d20d60ab4810823520220e2c36280da855b3b64330907f055a131c795469187ca39fa338c6270c4a116a31ec1c5038615bc35346038022003c0ae43a7831e183c1d34519a4aa180a17ac3fb07460bcc17a860f0a31088e1fd824f0576088c39b83e30c7a183c0c78d728c7b0f8c39b83fb049e0e9c95f8518856f208c15b427f8a8e19c2006c00d04fd06862cd81a08b670b342d94449859a1122305c3810e1918162d687ba8bfb172439f45778f5e1a42254c1d919ad0eee1d683ba85230034148408189520202154c62b0551114e23e86da85f70f1c17d43e187c2378a186c00d061911261e78a3c844b0dec11243bb877618f219fc4f50a350c564cf831508a50af639b8db483e30f540f8428587c20af20f8c60b0bfa07c40f68284853300ac3be92e0852b0a6465f8f29052a3c7206cc0d90c1618142fe81ef0aee0f64843844921120cfc4ac86a5121e24e44b688f30426074480f86b70d7a406c977901681b303644d9469387da254c49a433f8c1617f419f43b189c20ec2306c35b05d6374a011c6f9004515de3a9897c81b314d406c4449831a1cdc30644378702359a20ec2db081d0ea6350904083e713bc21b41b58f463b3c3cb8ec504c63b1a08dc5bd0ac5015e165840e804f16d40da40139f86004c1fb83f512ca253c4b68959127207bc0f682c9042607dc84140218592270200dc1d11abd004e00983a9082d004e0f881f300260f641df85771fe6009a009c1ef03da015c20c8021082e0f4c1eb90af00261c9c06c801b0fad004e0f781ed01b21f5c009801b8d264b92009c01b002601e408d81ed0e0e12143ec87ab0f5a147c20e8760804310640f8801b004207cc3ed83831d860f4c453893f077e063472c88fd02ae112208dc0130042060c08d47db929a) (ReplayFast.packedGroup 6 0x4c44b783f5024e08b42cd818706fa36e47ed83a313760a341a84259845a166c0c3823f083e1094210853105de20fc39a88351376096428542b5845a1c0414cc549131909c611f822d0e020a6448388b504e2152c2f2831d11650a661168549122209c611c823f045a108421188b504e214ca146c7350e120a62138c12701521312116c22d047f0a344bf422d84e2269c47a82b5118a061c2d18f3b249642bc42f85b71376244439a85a1045a08fc171895a856b061c380898d04fa26c42a88f3b249616dc2e389bb12221cd42d0812d05dd0a662128421053109c619289a7096e0f5c2d481930e02108421185e10bca0ad4462898d0b6e134c2a8827110821d9c26780ab1f5e256a192c27d13610c7606390ae85bb165c25082dd0a1909f62e28989051a25fc2e285a504fa266c47a831d05ea26ea18ec1870e022634270841f084a108c39a867d07a2127c40e87bf24f21d7444889a70b8633d448886e50516259a177c42508420bba186c125004a110428d428d8bca0a34274899a860321fc29e871906550a66116888e851b1d3c4dd829909b20a342d492a123b21b8c33d82c3134e0c047ba89b08603107c21284230b2e152424f82dd0a150a66380898c851b0a64249828c85331d3c48887b913750a363a7899b07da1c0420f8423137623d44c685a7039e167c270853512ce3dd44d88299060202a44ad828d12de07c44a8808b1e8623aa146c41f084624d403a87950d960a32181c3c506d24e94482430181560a6217ac5a70bc1081e2cd80f3040e12a2177c22d107e14c215ac91103ca23d2156c5a70bc50a6621084230b864a640df41f185c207c2146c7b3093d09f62c685e084e31094210812d0a6109663718046847f170c0558421084620ac267823989a6179200ec01d0ec502e605c81ca845f0bb4192422d884610943ad41398b4e10e2037c1a902720212028c05100dd089607e81a8844712ac31740e38316038c2c542218cf6476210cc255010908460218d6a83f3434495780ad23b100c631686750095004e009803083e3004c11141ef80260e9a0f6c0130dbd005e009801683d7004c34741e780261d2a0f2c0130e75018600980608353004c29d419d80261582005c0130015066e009865682eb004c320415180260542004c0130011026600980988173004c05c41698026089209bc0130c7504ce00986368253004c310412580261852082c0130209041e009860e80bf004c02f40d980260492025c0130bf50096012801381b2012c39781f1002503ee200864481af0f7405140d58dee347a053c1d30ac5012e06c8557009501f61c386a280eb0f04349406f8aba3b2202dc3671ca101560e885428097012c4d940518ab615740f2404d81d61472025c74d137101261ff82bc80630f6404c402f80b600e431a846c800f001c83c802f20a600c423a9072806707ac0e34031809640cc018800720f200cc31f905f08fa1c32019c04b206601240179053000e41e430b80330d761b4c83f906b08a618640179053000e41e430b886924e64ec427e886725ce0124018847d20e6417c037890101ae42047c08fb902fa0ebc06f87b1202100ce0179053000e41e40259033005a3b4401980a72021012e3cb80070d9e41e2024c031000e41e40178049202208fc15690328093012406d804d2042016c025907f000e41e46d38da9071618c401c82ef20660834236844704e6090c330904320be0c340ce84cb12820ad4795404d800e41e411a823920220e2c819404b800e41e40259033009a408411a838b202101360258ed92065012e00390791b4e36a411c823f0486408480890430072111c3f74049800e41e40179053009240cc11c823f04864084808904300963b4411086b51e5604dc83f404b8062001c83c8da71b5209f43f7907f0096417c23e877c80971304065906a809300c40178007055a41e2018d0730062001c83c804d20be18fc0179053098e0dc410c8f80806300c4810800720f2012c808823f20663b6483f804d20be132c024404b809a417c0189021000e41e40178039009640cc121904320e6106c1b780510226147c0838541190d012e061804a809b00c43ac404b819e177a018c04b01b6001c83c803120220e2c36890328097001c83c86c70d8a1e5c8194031800e41e411a803110d20152018c03120be0a64819802f20a600cc0039079046a49cc3d481290ff2124c12e807510ce1aac03e80db015a012c8358a3901923b42025c21108a60cac795804d009501f60039079046a00bc82980330f521fe49398681025101d6003907900ab00bc8298617142100d6303869480630a648198797053201d48194007806a40840039011053240cc0188f8100aa030c795807d0266033c06a407d806a40840039011053203ec819405580623e04003901100fa00d4810802f20a6410c119907302d211fc82f827100aa3ee20b4c007202200d48109043046600c47c0807d06e21e147dc4031806a4084003901100fa00bc8298031208608cc3524031806a40840039011053240cc01880fb890e11fc835905f00eb130c024c0c31e5500c603e8007202200bc82990730092203443c850501d61c9c840851f060617ac60683850e9e315a003d0730eee417c64e81ed00fa00d4810802f20a600c47c087f1063e001c84085250a82187c28181e700b2)) (q (ReplayFast.packedGroup 6 0x1a4e3498aba8d3b1b8c7664693a4962aba348c0cd20c914ee793853b20e1154e33e86811415145e33e868115b9094e1d58998840b145c51f85531499012e08384a105120a1c1298609040a012a347ca9711d62e62346cadf11d629a233ac54315bd19b63bd86a1143119a620b80c705010cae2d5832a86070764181431386262bd22fdc6cd0bf519962ef92c885bf0b7c73d46638a9e3afa32ec5a30cb901861ed8060891307342444661839a3ac2040c4df0ea62f7c3a980808caf36ac2b140e390b616ec2ed408181c602040ae8c688c9b39742ed45ad91d62e9a040c0811601142e55e80f5152507262c881c881031d4c040443793f223ac4e244358dae10d21a1c74d17b9020604085de85bb1d346334081810231a416e8bde8393022c0e442dd954a038c16e8543174d0b761f18a3701c6365472e86a107c636542dd85910bb6216442d878b0aba0bc457885770ae220a424585bb0b9213342268b42825303cc60140e381c604a40eb81df13c904a609480e303be02043a88a568253038c0ef81dd13a5040e3a68afe81c70d0c2ef40438b92040c021809b01260a3409481c48087172408180e305ba04a4146804286870d0c51b81d516010d0e0408a370473076c55241158b92365427885ad0fee1bdc1d08045038d038e1ee8115035902062e4873723b216d492f92c50102038c11c420f8cfa2f12021d235075a142c356403f841e010c01f8026865b30fc1964341886e2bd2189c31306860d042a046458c8a0002196c1550de20cb2324c4550cd61c64331464591921912323c56317a9191687c823522c519062ca81c88c7f18946b1463d876603a4304463ba02e37e481c432d82aa2cbc196463984a2021231bc03b006e146a00ec01d213643ec11a916a8c5f28a45108dd7149908ee38a823a8c4706fc9b08df28c4335bc14446198b9a2f8a288c45d0a221cb211dc7190e461862119c9df046608ec63e4233a01608cc80d46198942117230bd19d0466447a30ac74d16f903b62fa80ec8c1f415c83684692091182e8b285fb24121aec90645fb8d6a1b1c905418f831e4a8a219c6fb0865087e10f93030a8117ce3a68c528bd70e9c39844b98b2a154c25c45df8ea61d3463d45a5986630c42188c2e867b1be419e8d41259d162e99092ce8aef128438944618d3a11822b0c5930b2a2a8a2aecc711816357c552455b985a32b46af8ac4860305142e483008093093c02444298852150229dc29f203114ce75393330c1514c62b886488a471824042451d8cd619b402545178ab2155464540b987fe02e2288c7150941142e2b98084898b052426244ff8b1e13fa282c2f3057913fe2c88c9a89f30e0c37486f90e2642bc13c8e86899f0bac19bc213066d131e3df848b09fe127a262c13f0049130e3a68b1885ef1d3452b403586220bdc34885f9006904860408dc6801f006400781208983238c6c58687026512d61f18d9489630ffc2bb44ab8d424c3a250c68d0d12012a24cc75318e9120e1798dc488ff1a843bd4033827603f4019447b8862128223cc6e30a2110961ae8756843b109410e44358dd621e421a445781d2009210ec21d0be510d610e8782884b08743a4415f843a057a028c0510ab5108e07880f3183910862d08904883f1d34658440185da1d121b8cc3f044e019444a432787ee49f20aec5c30d4202ac25392970ef50396072806502b90c7616f82b5870a39ea12cc3e30a720d24317863308b908b637f8d1e843b087411682b503b607740e8897f1222231436e8258856b08b412c82b5043a08b42ca83d9249610043c7878d0f161efc41b885b134e0c744cd85b115e2117c4b386e306e10c7692589a7043a08b42ca841f0846138c24f831d0d020c9c86b895088030ad492589a7056a08741168595083e108c6af89670e260e1457886f90cf616c44cd88eb12a2296434484e3093e20843d9883710b60c742a3872d074e26c218ec21d045a16542ed831d0b7a03cc48886dd11890ad615a897e87eb0b8c85743af8e321cb21d3c7190e2a012a116c22d13690dd6486923886e3087420f842501ee144210ec22d043a26d21b7c15103850cb62e481290395087647a832d0e9a08744dd89a70aaa154c2a388c5131a26c41b7845718b6089492f436fa3b2107c210925f0962175c82243478352497a196c74d058626ea195c43d09ce404c25a4327918a15544d34101836242141d183a10136024c080432583c22f1c03581a88473172414681c504721ab218ec41f084a163c28642ef85fa40ea0f6c5c905020fe492f8c5b03da071a11cc0930251087647a821d047226ea081c4f9029e040c5304239845a08e210ec21d13360ad4929897e856b08b43a989b4843b0f948ec92a11b2a19ec3718493056a08b420f8425084626d44d3850b09c6087441c410182020a3400481c2856b08b415a89a10b2e265a16ec28d0c790ad62c7859113210a36059828c85334aac137828d815e009213ec26f07fa16bc0e19235029a15ec0d4806f047d09be059826e84e3030485542598e9a26ea11fc1050e8d079e1eb83f903cd08be1bd822e84731d344da422d84e2096411c823f045a23d42d48eb514920f5c04380eb04fa028c4cd427d883e109421182dc84e308b438082990649096613e89b104e2170415a8259051a04b4462428d847e09c415a85c104b2) (q (ReplayFast.packedGroup 6 0x7b41cf924b0ace29a458985db10b2216c0d0c78b106a06820f6c59103aa04b42ed849110b2216c1c683f1245e1e2c1648c3b03da0c741de42c987c636546d18c7119a62a9211dcea3093208ec6d185db10b248bc626811b1629079e04084c3083e153c09681e709ae173433281d50b2212441f383f30a160b8c940427d87a642220f3c081083e3a8c261854f03aa1734332859109ae176c42d878b0ad223ac3a681e684df04bc09b423f85d60cda09bc24905d60f1c0fb83370592385c3f3410584de09f40578137047e04141d1809b03520544874456386d63e1a211cea3162a329c62686a7184d0f763728dd083cf153c2c88b19158a04b426b81e683db159c2ed849103da0fc454b43bd8ac639543c941e783aa124428383f307e2079c629439388462a3c07a8ab6866f0fbc19b41a1830e13bc66981a101e60e4a1bbc25506ed0e662da873707ba0e62128c2ed07fa063415e825107b61bf41de44d1979a0ee454543998df2125493b42d587820b540fb8d5107320c1224ac93d06f619dc94a89e2845f1be4117433786ca0cda1c9c50d07261252135c0f50cc5009e1e382d706d607dc1358269010e0e64013426b85ae09aa208c3f90142234c17285f10ade104466092b5038d0ef61bd86f90406350409981510f4107b642d878b120a07b457541e7985a2fe40f38bc48477076c0ea8a6483af0a740e24169816e346c3b6406182d20ef403040818ea604d46348135148a0204052808107ee04d41718b0f0d6607fc9258ddb1836326c2688c4682a71d4c51b414f85c20abc08383e324ae0802071c59111d61e2c0714135826a172413b80808097196c676814f02a60f8c92b804a826b075c09a89e483af04d411d81d7146e020484382f68c5f0b5c0fb909e847716f409a808105ee1d4c51b83f705c64a041ec924b1bb607fc20989d3149a28a44fb8a2106b20fc417583c91abe03dc31787890f1a1b8c91787bd08be06f418285710ade049c0fb853f04762832241c753174d0dde1fd92f4826b04d41bb85cd09060e7c33285bd03aa0f946ca87530b221932241c13506ee2164917839f0ea607542de85631876173433291d925421bbc37a83e51b2a16d45788737031602041fd90d1015a095e2418256804f366c01344a3816202d401241c9886244ca09ac377026a07241cfc7531601072604086410ea6173433285bd174e16b4552808b0d021e3c27187bf0392128c638842f09e20e7a320c7530b9a199425a85bd0b221904326c4e30c9919062e68665096a0b8439b85bd10b2216c917878b0ac6157461d806186f601822d6c5ad15490dde04083f705c64a0404082e307ee1d340ff86411632492c5348b1309c60dda320c3f705c607fc2de81d50c822b149258ddb1cc22a5c54984b3157919060ea85bd07ee0b8c0ff85910c82492c6ed865707e22ff462484e30d4519060ea85bd07ee07fc61683b90f1248bc2b18c5306fe36dc33c8f1b0c2a2f1416b8c128a8b12cc54b44d183aa16f435343778aaa1aaa183c85910b648bc3c585630d1d0b7e3ef87c305ae0bec1834297920a23ac5c941ed90b2216c917878b0ac624145fe41e786ee0b7a08ac3ef03cd020608a8297010229140ed81d5156a2c3c0f686b283cf084c7074115852e020408a8a1903b607545458ae503da142a08ac1e7010204541eb82f723b2422467f8c5b24be434433d8a2913ee28840758087220a2832267c2cd04920fcc24586a109a1079e040811507ae0a5c26783f90b9207b466081c703ce053c2eb89090cd20a2c0d486970be24aec24b44cf852e075408a81930102130c2a28cff0ce9045614b8081099e190434e82810152274c2dd86a10ef620ac3c5828b022a24245108a4d1e82283234ec4cf08e5190617b84cf83b607543208a69050202a41fc85c9038e049c95c83d9152e0fbc2dd86a10ef620b43f4828b082a0d64267464787f20b9493e464183b615a63a68ac48acf0754240c1db14d111ce4e981d113c90a5e14b8bef052e02042b38a1909c6492c5f9855507b211cc54581ed19fe2b945e690890ad111ce2aa85910902022c5c582e5121211cc572456997aa16f42594567852e142e3a68bf888e716f42ed850710b22f349178ec30c8d0a5e14b808108e6492c27f448181e619040d085690ace1e3c3c687bf106e129434e850e852f0a5c2398081148a142c58781ed257224241458ab5188e12045db450ba496326c2aa83d907e6137c248812b2112311a14bc4730102057426b82970a1633fc1458a688a17151492583d90cea142c4e9467587b207b48ec908918b6497c5758af315be19ec56980eb010e4412285ca69023e0fe4334850b1ef1151648490d114d10a5e0c986b9052e151414586748a8b2bc42b78571070a0bc437c924b07b20b942bb81ff0e320eac395833d0ca6151235cc9e50a8624245064297a4961ae42aa8b130a86242414b46b98d560fe414080c324f91aae3558aea8caf16f435c85551892195c61146b989c616f4248850702562ff234ec67b0d3911ce23986b38e9a3292240cc1b09022db2239c08102ba130c1fc85c92572242466086a90d2e089c30a874d178a314c34086a108e51ab6475808b19dd1aae2dd8506850b0eb414244cf9526133c53c46a78aaa12ca352c21322550a161eb80a1050a384c2f846a38aaa141a010c2490041) (ReplayFast.packedGroup 6 0x43e26c848b17ee2f0c1e18681021e2b0c2cf808b06ea1292087c68124be48b40438cab2472165c48c40ff81fe043c01244b187c6296425a8cab071a357c3c08caf0f121b8c917845f08ba06f42b8856f0d12049c1d3853e893f1de45bd4451996a30aa178c2f10df20e1c1d78576883b357c075860519550efe16d82d316690ef616c888a871b0f1449a922f0ffe2dec1b0841c824710c48e1403d807a048c52a838d148a24241de8f3f116a1a5c2a98a0d14321aa426c86a1059a4834063917c877b0fe42e283d90b4e19a42f1438d871a42644e98a4513ca122c26c85c32172295c1de882b1f1a170c50c80ab0cd90ef61e8867d0e6a167c0c387b3111a1d6c24f8cf50a0249e4526438d948a17141de838d07ee0b8c79d81ff03da0efa1ded087071b279450683c1143100f60918a55007a0e341ea82e514a61c046d18fc312123e3420b82a102b628a44f28a1913ee0eb4098866705a2084c7e88fcb0eea18821c6c12314aa0e340f285c70f720a2c5228f3b077d0e360918a55007a291438082a113ca294c506838d13ee138433e85bf089e133c39e82d714321a5c17183bd22b10e364f28a53141a295c2e0908709b2133c50c41238246295401e84510b8e0bd41c6447b8b7e37ea228ca372132274c0e789e4824728dc52a81230e9e1ee452b44378d023d9a091c1230e7a0e32091ca45007a048c52a41618b2e122c26a847a8247295c4f28a37141a073c34083c30816274c2d3925f18b64a8404380eb0dc614d47ba82c309b228845298a4d09de165c0b08123081110462cf83cd011648e43e487e508110f0626c85c3099d0efe5068a571442274c3418a4c877b17bc22c43bb9abe0d9c9d2405787d60d6c175857500ad063e2cf8681077d00f652a8411031e00f47c6804705ca10643548727045308a435f8db2845340bc3689074807b22b40569087007a291429a924b023e0f648448229077627e44e189fb140a134407b8f7087770eec16685430492260c1de403da49614d475a8f89007a003c22843bd8f7226fa0c7c4110ace29140c78a0c87771a044e283bd086d063e1dd818f1432150c4e943bb831e0c5c1e0418f946e29140c78a0d0d02274c2cf83be831f476405692a10dea1bbc1dd83e5058612c429a85a70e6e316c7ba8dc5031e0fec4f28a0d1442294c51482d900e90ef63c7859f01160ef22b3c56714890c3e1878d548bdf1a142114505849e0fec28245678822159c38083e31b2a169c93a845f0c5a0d2451f8a4d08621aa450c86a1209d159e208824f0b4e07ac1f18d9524ea117c31682e108961c0451f8a4d0862409435f86d1209e193c82544ff939228bc07b8a1a8847196499982be88232954522838d08221a5c52b867d0846283450c85430e020b344e98a3f205a3ad4270869089a327f410989e688470b8c20c902d141a0b5c93d4411948a24247c683c1943205744f243bf91d6022c3c783bd8f7e10221c6ca370e9e295a19dc75318c50b763a982dc866f153c14b423b825a08ea18ecab30cfe29f218dc36b04750c1e1af823a8593153c2dc829684770b24482423981c608e43a98c6884730204071823b03b6075455a8b0f07ae0fe411c8c4708222edc3598c5b24be03ac043841723b20c6c163867b16da1f1460d423b8102038c64f854f0476311c09786b324960c1c2da8cff14924b148b38fb6860f038c0408c9f0476311c3598307161e492c64d812f0a9e2ad4188828b18350c461e4835f0bdd0c1e92584ff025e153c1f8826b89be124211dc0e304734234359400d9a461c0c33b8323001a4a52071c75301c506861b483c1081d015e1e183eb00ad05ee1b4817a81c7164404081bb01c6068413585b507ca4764950823b09322bc46ca867b0dc6316c92f92c501d6459c0438c0b18e213bc28790d10eda20e45d38bdf0f8e0f1c91c41a181c6020413581a10472138c2c8823b255a3cbc2d641a184d6038c04084e304722a941f1859104764ab424c85db1b2a216442d81a118e10a5e26f850684f71d34551426b8bbe038e0dd818d07f209ac39b83d901c600144ea827b23b24a8462d925f0c5a030434a81c30cee0efc19d831081c709ac1ec81bb07f2020407181db082a2afc1c2837f12123ebc5408a93152e29e418e8a8a81c7020413581bb060e138c11d83d90b220a2c7d7908901c616e42ed885910b61f343c5829709a21a3c5408a790d420452071c23b157e038c5df4307921206ea135c1bb01020c1c135431d8d0209ba183c9d51212107c145837f0e9a18545e28c2d18a607b4340812f026e142a135c1bb0102107c2dc854f09ae1d342b48507051630b20f6c3d71f5d079e3a68c72837702040f381ed0b6a0f9495086e3066e0e340dd839f03aa365457884e304d506ee0f391d90cf60f940dd81d5210e316c92f8adf15ca03ac0438cff21120b345758af30f8a2b4a0ddc4e30102079c1c691d9254218b434a86e304763a8c2c885db10b2216c917883519fe492c18e85910f2606ec1f383f301520c1c171816e871b0f9424c8b1519fe492c0ea908908450cde0f390d103d909ae638826b18150c765758dd116250c1e5f98dd1179907b604081e704763a8c0f684e30b22159c2ed885b0f1616b434683d921120c1a0f6c08103ce08ec26b81ec859303c4683423b8a9e155424c924b194d07b675185910476))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc5ed4045831e3192006cbc301462b34006804d008a328c2d88af10b620fa416c8ac303b207d4400818718560da4078824d05d63142022c04d014605340068ca30b62050c0518acd009a01140068ca302fe16c456182d918560da4078815503ea0e5c1ca8b7b03ee367c182859b0fc632ac3e3805711c50556400878b095232ac37b8c2b01e220043c5819f010e12a465588030f0e02dc0aa8caf02f602dc63f417f814601340a68045001a028c0268ca30b620ff40c682d9159a1cdc5fb83eb03ea20043c587c3158605fc25483df05da49dc33d8cab0e060dec67c417f809a00340518ca30b6230ac1b48bf707d607d4400878b04920b64561818709520c0c2b28cab11c619ec16f8b7a82f7049c0bd85510656324a022c04d014600342018b63008a25dc65185b103ea1ffc9178b170b86092a022c17f009a028c566800d008a328c2d8814386f609e2022ce27080637bc5b181430ffe20049178ca3162e01141b48c2a808b0b6456181a10e3a1e2c25485b107f6058c6158cab01e2093427886f705d2011468f835726664e5a0d0c793195d05fe02680a308062d8c1338b1682870b640fa81a10b62306a053c0a715d10136051840300c216c402681430382029413b876d0af6095c52a81410276067403b8af108062d341368ac318562dec0fb817e84db187494284ba82ff32bc6498dbd089e42a476b817f1b81095e05b826c8287100c03085b105b2028c56681430d522bc45618bf718a230ac0c382490d420b9c5bd8e191381050e026840300c2028c52a81c107fa050c1bc840082871aa495580a902864ae41fe82d908161014345825f07022b0c5fb8caf185632ac0c384ab0d42166c07b84ef0f9e38f48a088350eaa031c174825702660d420e0c1c1162d0a962b584cc80af19ec6a8404d8382028c5668057162e100c03080b704da16c413b857915e20fa416c8403054a2d3461588010f162b0c62881871abe0bac655824d0dee0132136d2ab14a9015e0e0840300c216c40518b1704da2bc4561818705b2100c61582bd17ee015c62842bd85ce360a152c3e905b21144207426d85b229549558bf70d521a84061902e8383028c13681c084f31be41768d4c8383100c03085b115e209e4201806101462b345618a5518560a940e08c50854b0fb40c482d905d60d6c20788010f16107412641c19856028c56182d9038109e620180610b622bc413c840300c2295461582d9054a07060e0825f195507061f681c116f50a966578c2b00ea314213cc0a3158509b60e78ac284cf16cc5fb425f87021a2c26042578b621a1c914845b085e11e2126c7df0f16068c0cf830506121594133825f05f5087605586a114761e6c98741cb8b662cd2051c3e50146072a0fac2d903422bc461541cb801a328a05fc5b317a5029e2d98bca801b2f0c201849300c200340538ac303b20fa4561824d18a1029e006840309260184053925f010e316c07592c507ca16d40b18c51017e2fdc3b68af11b2a459a05fc5b5078608749508af10dc6183461540a78806124c030826d001a100c249806119fe0fa416c8b1718a230ac0d087ff245e170c053400d8806124c03080bf001a05360ec8ac2801b05341fe818d017e100c249806102c61cdc0fa80b704ae0f7c176893d0df20dec24a800d08720cf42b781ca84af0b6434083c3158630ac2cf86ad072e0c0a0facac30a862fda0a6c0bf05b2100c249806116c605341ef82ed0df20dec19181f519b22b0a0a6ce2705b2100c2498061158630ac082c59f060502fe201849300c2058c12b83fd020a0e646e2925f029a02fc0e142578806124c030826d1c4e0f942da82d90806124c03091d925422bc46ca80ad0c5a1bbc12b8279162d095e1f2818b02c61cdc1fd825684f3100c2498061185606843ff922f094e2fda136c1d3162d09361b183bc8497029c628403f87ca16d4933803e848f0c0494f422198a21e04655421f9e8203dc6ad405b839e016a10ec24905961f8c3e3822104d9085e1fe874480c30184651414f85c2093c0a741af821206ba10ac3e3075d07061e283ba80c3018463c40dd85a21a8426c848b0cfa167439a81890b860fcc3bd82a7105620c41c8824b049a1ecc446875b0f3a1da4204913319ea0704152802d0c3e1b6406e8215042e08720a7c3b707fe05a2030c0610cc9043e035802480c3043c868803d1586087c0a783e307da073c2e1806118a212c461586f9070e0e341d78cae80c30fb417081f100c202a461581bf245e1ffc24f414f962e1db41ff80b7027605040a7421f97ee0fac169847f162e091c6288279195e051494f86a901661364350821f16f6084c89280c7220109e65fb83eb05a6091c62890d11586167c0c383e30d52122c26c86a116f60d841098d9519560e743ee881d057a30ac37c83870e262bc48d0856f228209e40638e8a857b365465584d90b3e03dc30686e308ba19ec899843100ee324a123c18d255648ec1fe80a90b6e122c26c86a1054e091c15e829985e601c414c447f97ee434423f8ac2875f0ebc28844cf80ee1dca1cec7cd08f60e74151447f839e05721bac0ab08fd043e01e810f06ea2f0c1e2859f030e136424582d90d02022c0c784a5039e207441387910f96069c6a780eb073a2c5c1058277195e15e42b7847b0ed632aa1bacac3044b497c62d806b0449) (ReplayFast.packedGroup 6 0x372082c1051799050e0988490820b04140a18151029a13e45fc414d829a054639e850a820f03ac083414d801e2fe20a1c75317bd041e1c183d3037e02a4503806b00e20ecc412864a820b2f3450c850b01af343c11c40cd81ae211a004c753001203345ef86dd0a1503360048753179a041414580cc820b0a2c6878342819b283c0718bd68013002406681050e9a1b746164105819a00243548909144208e49298b931526076c26f86a1059a40bc0679066819b00243a98c0a81070a9c2b58a2280131d4c066833900122a942ca8187010631d495686a90d42137c07284cf18d231c42778547020e207441988590bb6041408ec07718bd041e2458e9908f504162188161032a1432072c5df0b6202ea066c0cd05162bc42d880b8819b0a2c2ef40bf84720bda05ec54f0a8e293205dcaf10bbd02e611c8152816715642a78555192a02cc6584009a47e2f1c04d80930011020e0388082816b151c79740b3845a32b2050c1411129027e34b909e80fb0fcc515407385d60fbc1b940658b560c32030c3d71bfd0146038818308ad000e615800d1966003402b82e500a20b8c5e180030182031c1e38bf70cfe2dec0fb844901421f1c26e889117c601940398caa8007015c03e83f9246a15ec2b7889505020034172805105c63644354800309ce03345f18dbd04da2dec65781f700c1000e0068cb300ae0b8c16382e500a2494c03e8bf704920f1c1fc92350af615bc44a82811b221cd45bd8ac303ee061c00189c1013e025c0a88c5081430004942867280fb015c171805124a60b94163800d185636446f78bf701422fdc6598cdf0b422f0c58b80ab0cfe0924987807d0f9d02865608a7f14ce29dc1e590e6813b0bac1098935026234b203ec3cb0e6a223439c4073887a4b2c24682b91a6a0caa032c6e509f5018622790cc80a301445bd4057801a1992028c00d0cca0b94171869713261aa46c887fd21d630ac0fb8bc280972294028404980e601b4012400d801a14e400683e30e6e012c03e818d00ae093c1708197016e0ffc024895704020aec05d809d020e196c03284a101720c3c2b78e9480af01f40068647001a01f4868804b00c2058c1288057144e1fdc578858d014202f456140a198f20fa456183c503b207f4207407d801a01f41728fc3009501f6006804b016601f412782e101421fdc0308b1702c6211c63c81631586314409580bf0b1602d47d840bf816a3dcc05ec0f31955028605085b507c24a8205ac2db16f502ce03e804b00c2058c00686f9096a4a844238b1700ae058c5138dcd18f22b0c1e2840f10021e2c2548caa80fb012c006807d0e6e0b840f888a9016a07ba03ec04b05da01840b1800d07c61be41bd822f1a82080c25a871325420cf408e8689003204cc395875f06a5015e1df8bdb05a22d62025c00d00960b94193800d00964344030890902c62fdc6518e0702ba2c5a025cc791856018403e800d016602f4170824f02c6015c0c68197016e0ffc02482bb009603943b6405798a2058c1f18847096a296408f8ab908963ddc58b8ac31956015c0958503062102f600682e1049e0f8c0f880b1016a07bc2828107004a00e414140b398f201840068ca318562fdc1f582d321a204145614061801a14e4006803d21ae0182051c2e504e9020e94f81e10519002600485710ade071c0e283ab01660a340ba80e880fb43440064057839e088201fc4232521003602b800d07ea003402b807d001a015c01f90ae80ff032492f403f858e015c00683d9178630ac5fb8b7b078e09240fb86dd21122c5c6ef8c5103121aa46c88dcf138100d601a89f4801b003402b800f870a0f6405f400d80ae421c5e18057001a364435483f90146003c92985b107b249a4925811f08be1054393803f1522287c5e58b4117f6307c10980f31f2a3eac1968c24807f047c6c883f914aa2ae47c98fab1f5a07dc36785090cd23e9a006c00d00ae003c9298e06801f015c843800e806b2b440e68a76801f2f0c02b8a55211a003c03f8bcb150e2f4c5f58b3501e2022c01f400f80ae003c1fc818d07b200d203fcac300fe328a007cb171786003452a81cd15863644007403f8d023042007c0a314aa015c62d925f258a00fc049924b22ce003c70f8083017a04ac7e38f190156379a041cbd30782311203fc6810821000e1368002809b0f3461e4045859a1f52006cbc3009a01fc145807f1a1e003403f8cff008a2a8203fc04d00fe1b7402b407f809a063439b805707b20fe403f85b1211249f47998415210e117c33d872302860a042fe808313ad050e6158a5517ee3144657826f16f501fe026805707f20f640c69089210e053401ac73718b6497c01a807f23b1029e1fe836e809b00340a1804d17460f640538383017f1be438982530dd1029e006804d17460f640a18b9121120e248438b970d522c9c5c3835d075101360a1804d02c6029c03ec6e9075601f2053cd0f00c10136006804d15fa2ba41ec90871bbe2b443548ae303ee1a84807404d828601341fa8056809b050c006804d07b20e248448ddf014e02fc0e5835d24b1050e5e18b1700ae050c0aa817b85c60ad20aac14319fe2bc42d8814d97ee2b0c2a18ca28287028c02b826707b229546288c2b06be0bac0a185b124a62b0c9258cab1126117a0a1cca303da063c56140a3a11a015e0068c78809b)) (q (ReplayFast.packedGroup 6 0x314c350821306ba441a077c56903a2130a022c0250b7201140598753154a28dc19b8c0a8063153c01840458ea6011205ac54703e5020e0ae85b318d214e4241404597be011435486a120e2153408e407d954a16542dc8c71016a1572022c753004a0114030c17b03a22a92022c0a10bbe00942dc85cd008a06dc0e88a83152a04c4030853901de0dd494b807c80c3074454a8a8307e606dc0ba84ae808b0e7c5ef85d90bbe011429c84b518d231c425a85cd0d521a8403b853918be09642768122808b00242ec85d10bae177c012852503de30ec2418aa505d60f341668187008a16c435486a1010604846388d9500ee0e8462f80611e3d0486054818704920f3417585b909de03dc09084c91d321fea090c4ef04920bac2dc812104fe14bc09383350666070c15183a10f9e117c3ef84ac824320fc42087550ece0a92043c35d010d03f67178a4c813b0bac1ae821e810f0fcc04e406389fe00cc0944061a53636f403181c2806703c407a8a9c806304bc1834025804a01842da91d90cf600c492990d124de29240e2808701d600cc059908d145228645108a0d220a27da019c06123b24a84316803124a6434434a86070b6a29249378737031614942e6922d006603f422181208063018401892af017102fe2c786f2806301848688025255e48b44b981f909064a848ec86ef0062316c07e925f0e6e149422181ab01d6021c33d86e30b9a172c3a98009078e31c473a854709de143c41c927117bd01862e6806124a61992030c0bf004a177c285925307ae3cc46dc81dd071242bc35983ab07ce0fe430a869702160b1c261806103121d346168c53178a0f1c0fb82eb04921a040d241b18156077a0cfc48b08f620740e4404180824212012c1ed0bbe476495083e50b6a1cdc100802503da062c29285cd02a606c437781f918b600c407e819e81cb0394605420183da177c95781c4804b07b42e68025017207b49578664821b043454041fd816607f40e889c683fb02cc00489da83eb16042b984331d3d07be5ef83ef1875079e14380710419077e6308c3318d6122c40941dd85ca4a041d682b6834719ac0d1405b87da016a01ac43f006907561fc8668839716641ee418d87da0632051c3d50145046e0ea811a81670be4059400f85f2003a0e2c163047107060628c5883770f64009868b0e861a1c33585ea835f41b4363906e835316f40e88eb7003506966e587c083471c6422a842883430d9c16a419f8886371a0cbc67f1949043e412810e83231a84572418d87e62f7a086ca9303ee29e2026cf41143a0132020c10d0b5e218428d86fb0081044608884410a3d01be03b806e81430edc05040458b2a061c634808b0d02138c02680450f9215ac678413b97ae022c92240a187020632037c4f1048d019613b876d012e15e40a0813b00c900ce1fc83d700664b141a3828d0141009613b876d016e15bc2bd8141027606a403781af004906361fe82990e89020e2dd8c3b174e137c17586a1059a0924041417b960207745344175859a08720a6c20f176d051e1c383df0e6e08bc176814701fe06441bb40b18b5a31a204bc2550162123c04b8084826b2ea415f40e396424b92011c2f90046038c0bd80b881c70be4011817b01c903365ca80cd0d6a1aec90840cda4321b1c90940b38012008c06681d10166274c0598cff05ed03364f280b383aa12040599253047102ce0ef81d50b9a03340718af68047008c05982f702071c4c37c83850dd210641c58e8681af17e42fa871e816700240118105001e035c11c84c324a615a409683f30a9e16541354023801e0414004802302ea040c1f98753020604b42a780b30ac209aa059c103023204d2011c1530166008c11c40b3801e041400480b302ea05342a7810307e604b43c987950f161d4c081823904f6158455381a30922334c075818d0dfe1c6c3a684e518b906363a68c6e829b05340bac7530bcd053608181190ea604b42a783f3026b399c13541038ea6040a059c10519fe343c11c8753139228b42a189fe80ab01540ea81d1139d01564f081db14c9003e059805500122c5409a81d503a2003c17290c5139e43440ba400f801e107a09ac10500120154059814d026a0b9486241758e9a294209ac41f162a057409a414d820a002402a80b3029a05d420f8973177e150c55f41758926100c0dd8a52829b02cc20f8d0f193d04d668780d7148102ce02a8009016605d42498135064a06340e8814d0ad106360a684c282eb01540598493026a0e0c08290dd029a0c942b481558e9a150c5e2414d8926055409a40b380aa0534059817503a20e0c20c818d0d660b94007418d897a343c2b4417f8d421a920bac0b3029a0154082838308320b940ba800f0d6505d6687838308320b943a685b31789041e42d878b10b248bc1e681a50346021c08340b3829a02cc0ea8175010102ce02a80b3029905863a68cac81670414040925302c205d4687874d016505862de81610fee129c116922f0c32216426d85db0b26165456241759a1e0bda0b0c5bd1a1e277425f84a6829b00240a6415587061be410a800e82a301c4087414d961e343c2614055820a00243a9805503ce2bec67f8d0f153e0cec0e8815c80ab1d4c0728081073e015416e814d02b9015604087530df20bc49508ba718d20154552414d864a074413d40dd8156) (ReplayFast.packedGroup 6 0x1846f98789245e06f4093818500e60cbc03b8b4b16921b841d88b4680e7405c2e9901880c303dc17e8b6919b22c9202ac0cf09be18ea025c01b0046009c857807f210e0f646dc8af507120b9417c87fd058e1b742eb85d900622b4c59b81d1024500c606786170001009e17c801b0c2a009c929856900960bdc1dc8789245e1e9402a85f30036008c95c84c306fe009c929803108320b8c253850a80ab008c00d811b098602941fc85c90a162ccc11f404b8036008c17c802724a600c430a90af07120b9417187fd068201dc067861909ca18ea018c56901de076c44f82f6804f1854011801b01021acc857838905ca0b8c3fe86970682009c11980cf0192012a013c01b0046020485782e50d2e227c35985d701de12dc0388077019e032422284968047006c012841f07b2492c01380310046309c52981c524a616c455f839308be0ee4371878d0f7a14e45df8b79078e07dc1b5830a8063009c00d8025083e0f6485783891b72040c5bc82e51bbe2efc61381f720020d7462640278036009420f85d70bb2040c5bc80270062494c345853900aa2afc1048dbf03a2000457381f715b500c601281c514a6009400d841f0bae17645bc8027211a040c92590af05ca01fc55f81d116122b6c5778b11008a2b9a013d08707b20fe42b686a9082e033c902401b8ea6177c00d8c0b19fe2a9403080e501720bc42418c690062148200dc0730bbe006c05c815300c2009c552859507721e2c42d85bb09be176c2ac855518be035463840278b7601cc2ef801b017214e4241815307ca47646ca867b18e2163c2aa84df0bb6216c3e187df004e2d6a039c01b02a602e42ef81db255e2a9200dc5df00364abc552859500c216ec0188073073e01f40418c711abe1e2c42d84df013a176a041c0970d161bdc471807702221a1c26283a70a82086c394407d81062f7a039c5df0036018405280a115564a7c03786a918760e8461f809900fa1924748403180c2175c0e8839f0416028494f8c3b187e01f200dc5df006212d46388a5900e62a94634859100c2135c2dd80a30416093c1cf81d100361e243c5922f1052216c2ed8e91034607ac2b8856f0ae6122c05885310a7a0e9c226868908c21332058c127029606f41f88c3a814716ec2ef8031096a31c40398aa518d2028c1cf801b0f1220a41ba8bde8147177c01884b500c2028494f8c3b187e01f404ec0771d2101f63548bdf02fe2d6a018c073154a31a403084830062082c1cf81d10a4100c6241807318d22a94018839f03a223ac3c787bf0f1248bc0c685bb037e02ac09d4031878e0184050806f187631c40188b5a80e708942ef4061804a1262022c3c7006307dc04e4025808a018417183f703fe00948438106804b01f4022806100ca0b8c85783f7004a00c492582f70ad2130c2a7812d0b2a0c6c30a403183fe16e405e80a30b2a01cc1ec8ddb08260d640188a2904762bca018c03101fa2792039c3c90b2a02f43a685b905ee130c0b080730ab6141c330823b016a314c3c786c90daa0e5c17f8da30f8e09a45e240a38ad229a455e89d31bb6151203ec04500c20194012908701dd01961fb82e31f5e10641d2837f02d1018602280250b72177c3a98aa50b2a01940728c0b017231a405d87f7028e138c2b78c711876151c03085db10b2216c917878b126a02c40a78b0080c309dc0304065804a1d4c55285df0b7201f437b88e300ca02e40a9868b0d0e153c0ed80310a0e30ec27286cf0266317c159851d20d901962ef807d1b2a0e941d088e3096a00943a98aa50b2a0114032839f00c2028c03b825f18be30ec2a684e507e2050a051c0250ea601842418aa5031e31a203ec0250ea62a942dc8c710a8e01f414b815280fb00943a98c7105f2028c26f807c8147009455280f707920114030876d076e053c0938c3b09060bac03b8b5b18be0d740fb844f060a20f413f4065876e02dc3b68065028202b494982c480e700c47178a4a808b01cc0598045004a028c1ec924b023a04140048a93010e28846118aeb038a03cc1f985b11c0602fa08ec04501460f64844811c821b047c4e98abd14f2043407a8562823b01cc02280a3249602f41ec8025024204a40e281db006216c408e8c4882530094022807301460484059924b023e28a4526812908e638bc4f24129a496293407b8a190792061c48486a90d4228346a28249059a27044fb412187b2274c5458a97038a04bc29c8743150219ec09b8a78823b380c0f940a380e602cc05181078e9a30b2051c0250ad201cc16482f68063076c018408783b607f2018c595006101ce02280250e9a01cc0518db906fa0e8c1ec82170a162c645e280ef0b6501ce022802500e6041400480871ec6492c08183e700ee308c5fe8a9315d630542cd8547026207442728490810f42bc172874d004a16e430a8569163230b46298bc501de16540aa83f3062a24d435981610f32041c2a387d30bb61af408a4073808a42bc17282c707121d3401282f9023a04841ec8f632496377c1f3807700e62f545458ae517e604c40d440738b7201cc09181d1010e312462184e50971021e0438e2f16e9048e17c8a81021a2a5c53c83c704920bac109842480e729a45698af316262b7c0c383c906ba03dc12481f71b6201ca090c50b0c2a2c6462980ef010d04761c4874d06e21b74354850b0c2a))) (q (q (ReplayFast.packedGroup 6 0x1dc400b8145259a1a843dc82e7017a31ec34b82d1003645f200bc771006a005c05380431e7e02bc35086a9017e4a6c3dc8c7b0d2e006c91091f72432119c45291d4806b1dc405780a709ba242c84c87b910be31ec55285710b1a1cd40c3824718d231d401a8c70815f02bc03040bf815e199c05ec0a70f721bb2057c0a718be1ee494740a7916a03142f240439216029c00280af1e7e02f43b88909007a010c05f8a8517ce2e142d083d109b2122c04584a5104e1e440d380f105162f2205fc0a712121dc405e80051e7e0a2c5f78a8b17161a0c5e640bd814e02f400280af1e7e2fc450b8a890b3603cc79f80a7017a0014544877112122fb45c484d909160f3404586811e7102f61fc88b50b8e49f406382ac814f029c05e80bf018242e479f874f17f1030679f8bf4817f13bc05e80af017e124c01e854b018613ac0578493007a3cfc5f28431040e0302061c0bd09de16fc05f84d9015e124c01e80c3030e07642548d9703c5030e79f80c1862e2a2a05fcf3f0ee22fba05ecf3f17bd02be0578701048e15c442f40af9e7e029c00b8771015e1c045f240af97de13642cb8bf508c61524227929b0f722fe47328e690069029e4858f3f17e5026e2a5836901ea0e6a011c0231775017e171807e808719fc33e8b82806f053434081968017145c56c867f1619001600581e50086000c002400b806e017c005889480bf002c674856f053a2922005c00b01820012005c3f907ae06b40d9856f19d2071c057800b0212180a01bc3f907ae026c0d681b30ade48ec67481c7006e017a04dc3d70136024c13880a6817746248878237229502e6076829a816f17ec30586c10da6488205ac20d022d01460c080508167121401d9390810f0db41b58365010e028c13e80a4801300246c840038012000a006c009001900f6004803c816300244c940a9801221ba052c00918a1028e0048c2a8143002452a409d80122b0a04cc00916f5025e0048c90810f002463c408380122c5a040c009196501fe0048bf680fb00245e140618012324a02dc6d10d961afc8e391c92396189412240578742145202ac2c70b12098c1328ed4809b002402b404b8012015c012c0130096169c3dc85e50bc2134c27484eb0af201844e8804d004a073c1508aeb161e10dc5894025831e327c64d80251909013655f8aad14d22ad455e844f03121a042cb85491cd2067a025c013009601543a78c2d16323cfc3b88bf9194a01344858cac80ab004c025874f185a1f443a78ca500b61bb2009c055030e004c03e85a70f7217942f084d309d213ac2bc85b700c22efc6138b15193e323c65383e304b2073c2cf84311abe49d46c690490f121e3c33d84c680fb1d3c658401380aa004c2d387b90bca178427484eb0af201844e8807d15be2ec45de81cf004901f62d385e509d613a42f0857900c227443dc83e3230207ac12c927500fa093c170807280fb13ac27486a900fa06445878b071626113c21891ba80fb1aa437181cf019e0314039822907660eb439387210caa0d3c14a8bd5179a1e045f9407597ca05746424073819635f2009c0130e9e2f12009c0550026028400b8f3f0ee21aa4113874f16fa2fe46298ca505b6084c35084d92202449406384eb1da636f464a844f2235004e00980730e9e2c640e7807d18a601d416d86ec80fb0b841c08b7d06ce0b6c81140738e9e2c645fc81cf02ba1f4465240618dee3c4c471405580aa1ee40254055957e29a40c4804b0b4e179426984e909d62a0455a8aad07c612d493a8259157a19ec2cb8549086239340cf404b8e9e2b12003c113085a001a01ac67d033d00c63408af6804f3fd47b281b920e900962a48a32804719fc33e8bb2803719fc33e8b9c80271d3c616400f80b20562004c01b006a106401a801b004600c40408027004a0b8c0078009020e004c0dd908d00f900d600d8023006202040138385020e2d141ec924b0a7216c46ef845f0e4e012c01a90870625012e013801b070a041c1ec8023006202042d8845f0e4e14e46ef925315262d141718313010e0182018c0270046006c01290af07120b94171800f06822d143fe80550bae176401840358046020400e85d30c8a139c1024027804e006c1ec8023009602042d8845f0a72004c34592532496421c01a8073082e10641f383f90e4e0c4c0718b3714f22b4c73c807f0b2a0264054862280e700d400d8027210e008c025808105f214e434582092496494c08f801300e62cdc04181bb13da025a04cc0f101ee27c204bd00905de3dea041c313018601fe354864913da14ea039c027003642341ec8023009602040098073082a06ec1fc807d8e321cc4329854126424caa039c0350036009c84383d90046012c04085b108be0be429c868b04121c9c1898061819e01cc4bc85d3201208d483640358036009c84383d90046012c04085b108be0be429c868b0412494c92585d70bb201f43938313006a018400e40358bb2175c00d802300960204929802707b2173401a8b3703aa1aa4350920480fb0be420a83f908e6076c08640618e4e0c4c0678e328097006c0138023215e0e247b183ad0096004c38c87310ca6150409f8149033a01c4061810e8097006c85780cf0036008c01390af00fe0e2417282f90ffa421c1ec8db915ea012c02a8a790dba39e456986931ec60f9c163924b0f6e) (ReplayFast.packedGroup 6 0xe8408740afa2ae446411890c8814f443c8a58231217900163338004814b11d400240a38a92001204ec46f0009026e2358004813311a4002409788ce0012041c4650009013623b800480670134019408188060302012c4030049012e201804a80e704040cd40698c5202ca032c0a70041013e2388004808f0b6c16c82d316350056023804d0da2005429485271fb1013606e8fed0a5a485a023c0330da2011a003c00701f1011e7e680150a56457a019cfeb23ce14ac8fa402b81be055c38e93068033039c7368a6d0a261c1431b834a8027003404184eb002642e44e840138106031400680190066004c2e3887507fa075a009c3e31b2a006401988dd001a020c1f184e909d6020406280cb008e00142699099020203f412e80870af618e493a845f009a01ac0c1804301fe0c7c06980e100e6004c1d6824f017e13cc354834d18d201a4218918d1e06453c7ac9113237643040158b9a809b003400c90990a6a047a019d0b90019006600690b90031007e1688bd68033007c006808307c613a42758081018a011c00284d32132040407e825d24ea117c2f085790af6171c0198163008600640c0813d00ca093c13983210d52250400980bf18d20134390809700d210c48c6914f1eb2444c8dd90c1047a3e8417e804f25a501a65ec81b115f10136026842b16aa29bc07b8b3880cb020c006810107c649d407e853500e500660358071030a18f400c4033801a020c08085e10b8e0f8c22f9275018a011c27480fd007a019403480330b061c9c04c8873057d00ce006808309d200f41f1801f09d602040238005213203f4019406980ca003404184e9007a04042f085c707c6117c00f84eb010203140238005213203f40f880990e4e00ce29a803280cb003404181010bc2171c275806880670194026839300661544206860e80d3016403440998d52026200fc00d01060f8c080801e813303bc0b340818076020200fd2750bc222dc00f4097a3fe487c23391dc810f0bd40064047801a020c07e83e3008e106493e83ad003303f4065841b05050046008801900f1020e2f2800c8103212c061834a80070034001866480fb01f4368810680fb3f5435b8fd080bf019c313872c8013113c00240038132000c75c8003001a017c1c2808124a607b4086869701621aa4004842700f9020602f8385001a000c85780a10042027404080a50106028c0e680f107e204ac2e184f680bf1064001c00d058e03f4001805f05c601f41e983850492021c0508db918820eac08580090102029404e867f022a168408487ce810f000c1c282e300be03f400680970136494c34b86a90012021c8d6409b80fa0084041809d039a16ca04bc00d01fa01f433f80808067058c019407f852601fc76b82631e1101fe1308265219501d62188005800a01d462f40618d961b0c8154005a51e0014006874f012d00162d38f7500fe2ab4002806102323052030c06100fe2ab404d8317160d026e03f8aad000a0b0c64a8f8f015e28fc647812d0b82018403f8aad0b5203cc524927f01d6310c1f8835f02f1001664780af147e03cc03f8aad1916001462f809b251d001664780af147e03cc03f8aad0a9601842d48005149249fc58380eb18862bb42e083f10e2e0d945b3409b8a96018418b8535160e30542e0809b0966317c93f8c4280ff03cc0578a3f191e018403f8c950a6a305407883c9023a322c2a58cd303e61e3c3c686e30f8e1ef40239181102e317c5d8867b03422d9a08ec11700c101fe07980af147e323c3a78c5f00fe30541c2828b160e04b45b3827d1886056c69c407f80c21684210878d106e072c645890b160e122403f8be4815f01d462f80610e9e325411280c080eb018405782a1160e1794030807f09d201d208dc57b0bc1044657d81cd153d019608882b100c9045e37b88e30cba3b942e785e4816f182c05b86cf0d9245d2089cf3f00410446226806508ce11bc8a5410fa1b6015a086c2852501027e058809e821322343e183cf0e82291c134405180d60142083c6bf1fe904161a584450c66197203fc3f705c6105c1d2807f03821792081c681063904062d3800c80ff0dfc80a4069893601e202ac0551a61018e0318b2916d5018e33f867d164500ce0318033151901360268f9b1f4a11d47d1404d809a3ea42338f9e809b11bc0264065a2d601a48aa404d88d23e72010c04d001a0204080807f000a0194010809c80ff242403e402187a2061c39a8009051601fc05180a500420262080c27d06fe000c20c40ab832202ac59b40fd85ca155c02640fb81f61a8452e81d3150503ee0e681d90d422b8207ad0750eee417206ac0d514c6076457b40f3815e0a82077c0ef0322074c05f40ef81de05dc0b58ff081df46a40b68fe081cb15c40cc40e38fa200f206ec5270a523fda06ac1d3039a2a6a064ca5f150629bc46d80dd1535031e2b88f74818718cc09c40c18b4e14d47ba804a817f1a845ef40bd8a62496a037c13d01f5010e0358071019603142918150806b47dc36391f0802f005c01a83f91882000c8574035809a005e2ab80a7002e1dc401a8071088a3cfc8528941015e010c16986a9017a01bc4e88f2d253e17f4146406f80de45542c28465018a458205ec6a1229d01be238846722a643dc8ad80c5053e3d2201ac10100de1dcc0124017806a029c0218f3f0b8e)) (q (ReplayFast.packedGroup 6 0x3e940ca803c81bb08f41218014809301dc07685d48073032c002807700e2014402691570baa22dc073834b0092037414380010c6600641208b1d22b9000e01c8002814f029c001401b8036000a00ec01d000502f605e800281030204001410590ba000a081c817000503fe95b800281fb22b400140f99b86000a07bceb5000503d643a800281e749e400140ed9e76000a071c5c5000503762d1800281a7171c00140b989d2000a04dc5e10005022e2ee8002810716a4001400d800601c403b802510ba014476d88890066020c00680c88107000c06580c5080e3cec03b803311120144002841900e23b6c02a808303f601fc5ce8b1f00ea08f485b408380ee00cc4448051000a10640388edb00d6022431f828700ae079c3378291055e038c32880bf2376446c8ff83310b4901560288b5505ae0b445cf8bd900ae0aba027c00310ba001403b805501061a6c8c885d5009e460a041c051226e020c8c188b7114a465c36391948107014489b80a5232a22248cc80330d6a465a02ac003004a2174002807700a2026c04e809701060314065805523123d3c4448b8e80ab000c04e85d5116e2294073908500aa3d441438a811c4605f47698ffb1fba06e42948ada8107000c00280770d3617548c2402580062174002807700e2022c012903701da40ea012c0030116217403b802520ae02e434d90610baa020c82440b980a240a406280b9116e22940d740b99e4e415c0228889099641c2019c0ad05350096001808b10ba01dc038805101e6032c01290271d9603740228033111203d407b801301721ad406940f783f6401411e82611655037681388b7114a416c3639058804b000c065807100ee0314002805101ba027404b80250baa22dc45280e70696168c80581b5050e18cc00c823d163a41da012c045004a2224265904e81e7000c34d85d501e6415404b904681e7026c027904481171ddc001885d00ee01ac2f2800300a203140658453266626ac01f80ad00720a540da8287011503b604e8097206a3b6c81e40ad815a004c0764049800613a4028804901ce032c03f4085800613a40288453010a4534357914e81e30aec28c82c081df426400140eb8cfa2bda074c211063e1cca007c00f1e19039602880c50269038e1ed828900ae390c30440c380a2030c20580dd0631037e58f82cd1659037604e80972056229481240af846e08f4847405d80ba01e6243888880bb01a42298092807326ac2fa89d100ba00e4590820d00f2078406e80428127037c04980af013a46e206fd1c9242202648f440d3a09a025c82d40cfa43247dc04b91d4819345348ac809722d9031e8ad914f012e45ba061d135226e025c89d40c19e963d1c04b8f48816704440e981d914c900c606a8681150207640e680308163497c34b403180622b5a057c09323a1029e2ea8125003902860818a80813f2c4c0e681d31539024e052809723dd01b607180a0809b0304024c093013202948aa403d953a01d454d402180423d547ad80991ebd00860108f53014a3d72010c097013a3d5a007c00f1dfa0264782400f813a029477c400d8d62456a000c0e1001a424c000909b00ee139c026803c801b00042758001000a11f484d806d001a139c06280cb007a3ffc010816d02e63eec7c280df001e4a340248345270e18e404f40018002000a026c1771ffd000684d804d212e027484e8097212a229404d84e90001021601d8084809b26ac026800108a6428484d8653213a029484a88b70d5e427a042c5ed0695013684d804f009a4254155909c80d313ac001401980ee0062028c5570005001e658874f18e900161c480030306001c00287270cba01a2002c0030bca01dc003803b018a22dc063800500a2000c0c1806b0186032c06785d50696039c14381b5003617d4319858109ea0544069808504560ca4972804b163d001e05380c7000a01440c0818310ae1c9c28f83870e4a001c0258c6b153e0e3c60240a7818e01dc00289d10089022e9728b1a808b00cc82c906d012e412a019c033013a02948224033a0ae026482440259e4e3c8c04b8f20803b00ec222801b8b46366200ad0df2192025c85e400580a2000c1c380c7004a01dc0618381000a04040098117003600546028a9f16ae318c61a8c6b008a2e8200dc7270ce2205c056866e802b000c06180c707020014009801b0bca033c03b89d10302005200dc0d70e46205c05686950c0e1c7a002c0030bca000c1c08051070e031c012807100ee030c05981810306032c062800503ea006c0a88043043231a405f86a918f6022c064401b8b46041419f4005818a032c0678c7b0baa0074053801b0dda001401940a78162093c62c403393a202bc15f884d111249540198245014d02be2f48583175200cc07680a797022bea00ec9d10196033c63d89410d5202fc634867d01ca03a486c86ed000a02bc00e8097014d03a60669221014a4752045cc7b0cfa1a5c5d3808b1e21039605c82a9050e3c448be90eb04c22e9a070c5e50005031e06380771e5a0382063c0030b8a0604063853c81c306046408002817b17140728587017903762b9811a81a7128c10c40c38fa2000a060d14b22ae025c8b54093a29202748a240518006060c2d4922b07462194065809301ca0142059c1830302000c2e381c707563b4c03880c5051a039407440b1875a) (q (ReplayFast.packedGroup 6 0x32c05c80510cf6003400d800f00060184008806d0d96452c7768f4d0c3601ec24e802d0876202c3b78091011e09740c9803101fa002a007c079001b19ec03480510025001e07989d0800b0014007400180d2001c44480b9000201a40198006800300340288069017200041a48013803a1b2c35f80ce801b1ddc003c051001a004c0038453001f00540079174800f004c03480b900020d2402880070099005600786bf2441004e00680b9000201440568013002a45dc00c9157018a132c7a64015817202b400c80010026003403480b906921afc8f880098012474a006c069017200041a48051002219ec056800d002702e4122801326cd004600886c300b900460288005801e014436886b722f900060289255000a003c2fa80690002003636886b722fa088c8a780991356456a000c05124aa0014007800d0bea01a400092210446474c00c91f10013025c90940018bea184435f917b22ea190c318862d000245e40f486d70d3e057c292800908b2455a007c6b10d961b0c8bb4005819602e402886250c4e18fc08180370bea01a4312862924aa032c028800500ca00548578fc301ee0064036811f003a1afc00840058c4a003406d8627020601a402880cb0c7e18ac31492550c2202e400286ed001e01d48ea86bf2299003e5de82d70c5e00048be917f03d2190c34f8434801b008c01383a5074201a403392550bee17e406580b900a2175400680d301c6035c00f804500063ae40078017018a03c2006c02700ce026c1d092550bea032c05c806900a215c40808083003e011402680030c621a5c062806d07aa0f6c91a8021055e009408f853d0da20032013c06900ce49542fa80cb0172014401380290046026c2b880830006007c03682230c621a5c022804d050603141d6824f246a008420b80170a7a1b4402c802b001900a6013806900ce495406580b900a2034c071835501ae03e4001801f1d72088c318869724ca0092013c5f70bea040406c402580a2005c11440238bea006200fc5d5000e007200dc1130d51006603489aa802f01b405c8069013e005c06a80fb00790046028806902c6006400f8011197a006c0b681651f55007e05c806900a21b2c114803320f5006e05c806900a23db403e86cb02e600cc7f7401982c640bc7cb801102ca32f47ea4017801202ca00ac0511d71002e00581cd0141003e07780b0801b003400a817302e2003c8f391c7234a09841da89cb224d00360068fa8800b0014652400d801a025c0528fa4801b3e7c04e8f9a800b1d3c634400381c20014006805f00a201dc035800301c64a6c05c8071001a3b6c4448033003a00146dd80cb018a15e433786010bfe1954328872d002e03fc0208028802f014415f80170026020400f82d705a22dfa00bc051057e005c63d80bf0af20064634877f003619f407480b5235a02bc00f401d818e1ac40644019802e02fc63d805518d201d433e91d4802f0b6c1698b36801b00140018dbb019601c403b80c5017201ac071929b01a615fc2be857b0af2014400680ad116e4a4c026801700323ff400e8b211af6111c13980430c7201bc71b401d80a210ac00f80130dd9006605c80ad00a203941fd816f055e1a5200bc00504b50036002800300e201dc05c806b01c64a6c028800d009a0d2c3198732801b00140018dbb019601c403b80c5017201ac071929b01a615ec2b7857900a2001c2ea80e70696006400e80a7210a0a1c92a804b02fa086416780cd017e009c04e8034800f1b2c0494003800a01dc038806b00a204140038049001a031406592a725364ccc4d5803f00064a7c2fa80ad08560a1c1a58017003f011c06f401788a601444d580ad019a005c00f80ab22ed007e0528084802f3d340528f46801b001c082807700a200340688a15002e02dc03b801e802f1ddc003400d802e0034003401781160404028810500ee001c038806b0eee26ac00b85f50bfe025434c80b6803f02b44d54017a536131405e400d80ee01ac309400781da021c03b8005020a001c2ea80170092003200bc0512276464c8c38099234a222401991a90d6a469a006c077020a17540038051001a013402d802500ee04142ea8051001a0134203800701c2032c00780c50042058c00b801f00462d4c0548af704860a3a011c075093a2d540498daf01b9007e03b8007001a008c08285d500a2013407080c5003e0082011d213013247aa00fc6bb0996479a006c077020a175407080cb018a001c0128051001a2224046805300660144203805500ea2d4c00f82d7057e2e7429b8286800f0384011804f004a04140028077018a032c07685d51b76026c0808007080e030a003c05100d601dc00285d50112025c04e8b5b005e2224019800700720302003c0771112014411b80550146001c15f80bf2225001e2c18533000d00be02687310e66037405d865f005d00e626580c6804701ac0388077009e014407080cb011200340828039004602b445b8057004a101c0248b5a80af090c11b80dd223218c4236404980a242ba01ec0752375008e0278025020a03840068039080e032c03b80c5000a01440248021012603b401e802300fe03746dd8b1e80471ff459085f50bee18d40398063048646dc78391f304ca140c011403d880e001403b8051002603bc2af805718f603d407581b90d8e3fac0be91b71e0e) (ReplayFast.packedGroup 2 0xe1000201a400380b900d2014400188a5007622dc1a592550009000e03480510006004c05c80690066014403480030016003402686bf0011003604c86d10d6e453a005c00b0da21adc8ad400ba3e21afc8ab4003800602e402e80ad2525000e062800109fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33197 : (runProg 6 (evenMask 217) (s33197,get4 s33197 0) p33197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h39 h56 h63 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z7400 u80 80),(R u1 Z3 1)⟩,⟨Z908,Z4956,(R Z7797 u108 108),Z908⟩,⟨(R Z1604 u127 127),Z5599,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2512 113),Z6456,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R Z7486 u80 80),(R u65 Z227 65)⟩,⟨Z1140,(R (R Z5101 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1856,Z5756,Z1856,Z1856⟩,⟨(R u56 Z2750 56),Z6608,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z489,Z4210,Z7574,Z489⟩,⟨Z1323,(R (R Z5267 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2144,Z6136,Z2144,Z2144⟩,⟨Z2990,Z6996,Z2990,Z2990⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4552 u63 63) u127 127),Z7680,(R u68 Z599 68)⟩,⟨(R u124 Z1449 124),Z5421,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2322 109),(R Z6302 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3422,(R Z7200 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3674,(R Z7421 u80 80),(R u65 Z31 65)⟩,⟨Z962,(R (R Z4990 u63 63) u127 127),Z7833,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5636,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6488,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4056,Z7508,(R u72 Z287 72)⟩,⟨Z1169,Z5143,Z1169,Z1169⟩,⟨Z1946,Z5809,Z1946,Z1946⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6656,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z509,(R Z4272 u84 84),Z7606,Z509⟩,⟨Z1354,(R Z5317 u84 84),Z1354,Z1354⟩,⟨Z2187,Z6178,Z2187,Z2187⟩,⟨(R u124 Z3080 124),(R Z7072 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z693,Z4655,Z7708,Z693⟩,⟨(R u93 Z1484 93),Z5458,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),(R Z6332 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3470,Z7253,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R Z7440 u80 80),(R u65 Z68 65)⟩,⟨Z1004,Z5023,Z1004,Z1004⟩,⟨Z1756,Z5667,Z1756,Z1756⟩,⟨(R u49 Z2579 49),Z6528,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z382 72),Z4114,Z7527,(R u72 Z382 72)⟩,⟨Z1198,Z5185,Z1198,Z1198⟩,⟨(R u39 Z1983 39),Z6050,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2850 56),Z6704,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z543,Z4330,Z7639,Z543⟩,⟨Z1394,(R Z5347 u84 84),Z1394,Z1394⟩,⟨(R Z2239 u108 108),Z6214,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3183,Z7092,Z3183,Z3183⟩⟩,⟨⟨Z750,(R Z4905 u84 84),Z7743,Z750⟩,⟨(R u29 Z1501 29),Z5501,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6371,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3527,(R Z7313 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R (R Z7461 u80 80) u108 108),(R u65 Z126 65)⟩,⟨Z1107,Z5063,Z1107,Z1107⟩,⟨(R Z1817 u103 103),Z5718,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6570,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4150,(R Z7547 u108 108),(R u65 Z440 65)⟩,⟨(R u72 Z1230 72),Z5224,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u56 Z2042 56),Z6086,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2942,Z6955,Z2942,Z2942⟩⟩,⟨⟨Z564,Z4450,(R Z7660 u108 108),Z564⟩,⟨Z1418,(R Z5376 u84 84),Z1418,Z1418⟩,⟨(R Z2268 u60 60),Z6260,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3325,(R Z7154 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z798 u8 8),Z4931,Z7770,(R Z798 u8 8)⟩,⟨(R u93 Z1534 93),Z5542,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6416,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3566,Z7349,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R (R Z7404 u80 80) u108 108),(R u1 Z11 1)⟩,⟨(R Z931 u84 84),Z4961,Z7803,(R Z931 u84 84)⟩,⟨(R u64 Z1624 64),Z5606,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2516 113),Z6464,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z255,Z3866,Z7493,Z255⟩,⟨Z1145,Z5113,Z1145,Z1145⟩,⟨(R Z1865 u108 108),Z5769,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2769,Z6616,Z2769,Z2769⟩⟩,⟨⟨Z496,Z4220,Z7588,Z496⟩,⟨Z1330,Z5279,Z1330,Z1330⟩,⟨Z2156,(R Z6144 u108 108),Z2156,Z2156⟩,⟨Z2999,Z7004,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4570,Z7691,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1458 124),Z5429,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2326 109),(R Z6308 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,Z7206,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R (R Z7427 u80 80) u108 108),(R u1 Z40 1)⟩,⟨(R Z984 u84 84),(R (R Z5001 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5645,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6500,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z4064,Z7513,Z300⟩,⟨Z1173,Z5151,Z1173,Z1173⟩,⟨Z1960,Z5845,Z1960,Z1960⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6664,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z513,(R Z4280 u84 84),(R Z7613 u108 108),Z513⟩,⟨Z1358,(R Z5325 u84 84),Z1358,Z1358⟩,⟨Z2198,Z6188,Z2198,Z2198⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7078 u80 80),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z714,(R (R Z4672 u63 63) u127 127),(R Z7714 u108 108),Z714⟩,⟨(R u93 Z1488 93),Z5464,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R Z6344 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,(R Z7272 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3730,(R (R Z7446 u80 80) u108 108),Z88⟩,⟨(R u29 Z1044 29),Z5037,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,(R (R Z5692 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z6540,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z4124,Z7533,(R u72 (R u68 Z391 68) 72)⟩,⟨Z1202,(R Z5194 u84 84),Z1202,Z1202⟩,⟨(R u39 Z1990 39),Z6060,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6936 u80 80),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z547,Z4348,(R Z7645 u108 108),Z547⟩,⟨Z1403,(R Z5354 u84 84),Z1403,Z1403⟩,⟨Z2244,Z6224,Z2244,Z2244⟩,⟨(R Z3208 u128 128),Z7109,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4910,(R Z7749 u108 108),(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),Z5514,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z6382,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3533,Z7318,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R Z7465 u80 80),(R u65 Z130 65)⟩,⟨Z1117,(R (R Z5072 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1821,(R (R Z5724 u63 63) u127 127),Z1821,Z1821⟩,⟨(R Z2652 u60 60),(R Z6575 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z455,Z4166,Z7553,Z455⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨(R u72 Z2071 72),(R Z6110 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2969 u60 60),Z6973,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z569,(R (R Z4468 u63 63) u127 127),Z7664,Z569⟩,⟨Z1425,(R Z5383 u84 84),Z1425,Z1425⟩,⟨(R u45 Z2303 45),(R Z6268 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,(R Z7173 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4938 u84 84),(R Z7777 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5553,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R Z6424 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3575,(R Z7363 u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7409 u80 80),(R u65 Z21 65)⟩,⟨Z936,Z4969,(R Z7818 u108 108),Z936⟩,⟨(R Z1653 u80 80),Z5612,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2522,Z6472,Z2522,Z2522⟩⟩,⟨⟨(R Z270 u8 8),Z3877,Z7497,(R Z270 u8 8)⟩,⟨Z1151,Z5122,Z1151,Z1151⟩,⟨(R Z1920 u103 103),Z5781,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2781 u120 120),(R Z6630 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z500,(R (R Z4251 u63 63) u127 127),Z7592,Z500⟩,⟨Z1343,Z5292,Z1343,Z1343⟩,⟨Z2161,Z6152,Z2161,Z2161⟩,⟨(R Z3023 u60 60),Z7027,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4595,Z7697,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z5438,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R Z6314 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,Z7210,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7431 u80 80),(R u1 Z44 1)⟩,⟨Z990,Z5006,Z990,Z990⟩,⟨Z1723,Z5654,Z1723,Z1723⟩,⟨(R u113 Z2555 113),(R Z6508 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4082,Z7517,(R u72 Z329 72)⟩,⟨Z1184,Z5160,Z1184,Z1184⟩,⟨Z1969,(R (R Z5862 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6678,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z531,(R Z4292 u84 84),Z7624,Z531⟩,⟨Z1369,(R Z5331 u84 84),Z1369,Z1369⟩,⟨Z2211,Z6198,Z2211,Z2211⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7084,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4691 u63 63) u127 127),Z7725,(R Z720 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z6359,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3496,(R Z7295 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R Z7450 u80 80),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z5045,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1783 39),(R (R Z5701 u63 63) u127 127),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2603 113),Z6546,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4132,Z7537,(R (R u72 Z403 72) u80 80)⟩,⟨(R u56 Z1208 56),(R Z5203 u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u39 Z2001 39),Z6068,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6944 u80 80),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z555,(R (R Z4367 u63 63) u127 127),Z7649,Z555⟩,⟨Z1409,(R Z5363 u84 84),Z1409,Z1409⟩,⟨Z2251,Z6242,Z2251,Z2251⟩,⟨(R u64 Z3280 64),Z7122,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z781,Z4916,Z7754,Z781⟩,⟨(R u29 Z1510 29),Z5526,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u64 Z2451 64),Z6394,(R u64 Z2451 64),(R u64 Z2451 64)⟩,⟨Z3539,Z7337,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3813,(R (R Z7470 u80 80) u108 108),(R u72 (R u68 Z178 68) 72)⟩,⟨Z1125,(R Z5078 u84 84),Z1125,Z1125⟩,⟨Z1829,(R (R Z5737 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u49 Z2682 49),Z6582,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,Z4182,Z7562,Z471⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6118,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2976 124),Z6984,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z577,(R (R Z4512 u63 63) u127 127),(R Z7670 u108 108),Z577⟩,⟨(R Z1437 u60 60),(R Z5398 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2314 109),Z6276,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3376,(R Z7189 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4945 u84 84),Z7783,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5570,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2499 49),Z6432,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3586,(R Z7379 u108 108),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R (R Z7416 u80 80) u108 108),(R u65 Z25 65)⟩,⟨Z944,(R (R Z4978 u63 63) u127 127),(R Z7823 u108 108),Z944⟩,⟨(R (R Z1657 u80 80) u128 128),Z5623,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2526 49),Z6479,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z282,Z3935,Z7504,Z282⟩,⟨Z1158,Z5138,Z1158,Z1158⟩,⟨Z1937,Z5800,Z1937,Z1937⟩,⟨Z2785,(R Z6639 u108 108),Z2785,Z2785⟩⟩,⟨⟨Z504,(R Z4258 u84 84),Z7599,Z504⟩,⟨Z1348,(R (R Z5312 u63 63) u127 127),Z1348,Z1348⟩,⟨(R Z2183 u108 108),Z6164,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3033 124),Z7064,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z686,Z4604,Z7701,Z686⟩,⟨(R u29 Z1477 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),(R (R Z6322 u80 80) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,Z7242,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,(R Z7436 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z996,Z5014,Z996,Z996⟩,⟨Z1736,Z5661,Z1736,Z1736⟩,⟨Z2575,Z6516,Z2575,Z2575⟩⟩,⟨⟨Z340,Z4096,Z7523,Z340⟩,⟨Z1193,Z5173,Z1193,Z1193⟩,⟨Z1974,Z6036,Z1974,Z1974⟩,⟨(R u56 Z2846 56),Z6683,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z537,(R (R (R Z4310 u63 63) u84 84) u127 127),Z7635,Z537⟩,⟨Z1388,(R Z5341 u84 84),Z1388,Z1388⟩,⟨Z2235,(R Z6206 u108 108),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7088 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z729,(R (R Z4730 u63 63) u127 127),Z7736,Z729⟩,⟨(R u93 Z1496 93),Z5489,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6367,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3503,(R Z7305 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R Z7455 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1088 93),(R Z5057 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1812 u103 103),Z5711,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z6554,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4142,Z7542,(R u1 Z415 1)⟩,⟨(R u56 Z1216 56),Z5213,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6076 u108 108),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u49 Z2901 49),Z6951,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z560,(R (R Z4418 u63 63) u127 127),Z7655,Z560⟩,⟨Z1413,(R Z5368 u84 84),Z1413,Z1413⟩,⟨Z2260,Z6252,Z2260,Z2260⟩,⟨Z3319,Z7133,Z3319,Z3319⟩⟩,⟨⟨Z789,Z4923,Z7761,Z789⟩,⟨(R u93 Z1530 93),Z5535,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u64 Z2455 64),Z6408,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3546,Z7341,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z3847,(R Z7477 u80 80),(R (R u68 Z191 68) u84 84)⟩,⟨Z1134,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1134,Z1134⟩,⟨(R u68 Z1848 68),(R (R Z5746 u63 63) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2731,Z6594,Z2731,Z2731⟩⟩,⟨⟨Z481,(R Z4190 u84 84),Z7570,Z481⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6126,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2985 124),Z6992,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z586 u4 4),Z4532,Z7675,(R Z586 u4 4)⟩,⟨Z1442,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z6286,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3386,(R Z7194 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z895,Z4952,Z7788,Z895⟩,⟨(R u93 Z1582 93),(R (R Z5586 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z6450,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3594,Z7389,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R Z7401 u80 80),(R u1 Z4 1)⟩,⟨Z927,Z4957,(R Z7798 u108 108),Z927⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6458,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3856,Z7489,(R u65 Z232 65)⟩,⟨Z1142,Z5104,Z1142,Z1142⟩,⟨(R u68 Z1857 68),Z5759,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2754,Z6610,Z2754,Z2754⟩⟩,⟨⟨Z491,Z4212,Z7582,Z491⟩,⟨Z1327,Z5271,Z1327,Z1327⟩,⟨Z2150,Z6138,Z2150,Z2150⟩,⟨Z2991,Z6997,Z2991,Z2991⟩⟩,⟨⟨(R u68 Z605 68),Z4556,Z7688,(R u68 Z605 68)⟩,⟨Z1451,Z5422,Z1451,Z1451⟩,⟨(R u109 Z2323 109),(R Z6303 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3427,Z7202,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R Z7423 u80 80),(R u65 Z32 65)⟩,⟨Z979,Z4992,Z7835,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5637 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6494,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4058 u84 84),Z7509,(R u72 Z288 72)⟩,⟨Z1170,Z5146,Z1170,Z1170⟩,⟨Z1947,(R (R Z5810 u63 63) u127 127),Z1947,Z1947⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6658,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z510,(R Z4274 u84 84),Z7607,Z510⟩,⟨Z1355,(R Z5318 u84 84),Z1355,Z1355⟩,⟨(R Z2188 u108 108),Z6182,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3082 124),(R Z7073 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z694,Z4656,Z7709,Z694⟩,⟨(R u93 Z1485 93),Z5459,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R Z6334 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3471,(R Z7258 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R Z7442 u80 80),(R u65 Z69 65)⟩,⟨Z1007,Z5024,Z1007,Z1007⟩,⟨Z1759,(R (R Z5671 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u49 Z2586 49),Z6534,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),(R (R Z4118 u63 63) u127 127),Z7528,(R u72 (R u68 Z385 68) 72)⟩,⟨Z1199,(R (R Z5186 u63 63) u127 127),Z1199,Z1199⟩,⟨(R u39 Z1984 39),Z6052,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6887,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z544,Z4334,Z7640,Z544⟩,⟨Z1395,(R Z5350 u84 84),Z1395,Z1395⟩,⟨(R Z2240 u108 108),Z6216,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3205 u128 128),Z7093,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4906,Z7744,(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6372,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3528,Z7314,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R Z7462 u80 80),(R u65 Z127 65)⟩,⟨Z1108,Z5064,Z1108,Z1108⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨Z2626,Z6572,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z4156,(R Z7548 u108 108),(R u65 Z441 65)⟩,⟨(R u72 Z1235 72),Z5230,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u56 Z2044 56),Z6088,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2946,Z6963,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4462,Z7661,Z565⟩,⟨Z1419,(R Z5377 u84 84),Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z6262,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩,⟨⟨(R Z799 u8 8),Z4932,Z7771,(R Z799 u8 8)⟩,⟨(R u93 Z1535 93),Z5546,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6418,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3568,(R Z7355 u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7405 u80 80),(R u1 Z12 1)⟩,⟨(R Z932 u84 84),Z4964,Z7804,(R Z932 u84 84)⟩,⟨(R u64 Z1625 64),(R (R Z5607 u63 63) u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2517 113),(R Z6466 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z267,Z3868,(R Z7494 u108 108),Z267⟩,⟨Z1146,(R (R Z5114 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5773 u63 63) u127 127),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2777,Z6618,Z2777,Z2777⟩⟩,⟨⟨Z497,Z4232,Z7589,Z497⟩,⟨Z1333,Z5280,Z1333,Z1333⟩,⟨Z2157,Z6146,Z2157,Z2157⟩,⟨Z3015,(R Z7009 u108 108),Z3015,Z3015⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4572,Z7692,(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1460 u84 84),(R (R Z5430 u63 63) u127 127),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2328 109),(R Z6310 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,Z7207,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R Z7428 u80 80),(R u1 Z41 1)⟩,⟨(R Z985 u84 84),Z5002,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5646 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6502,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4070,Z7514,(R u39 Z320 39)⟩,⟨Z1177,Z5152,Z1177,Z1177⟩,⟨Z1962,(R (R Z5846 u63 63) u127 127),Z1962,Z1962⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6668,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z518,(R Z4286 u84 84),(R Z7614 u108 108),Z518⟩,⟨Z1359,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1359,Z1359⟩,⟨Z2199,Z6192,Z2199,Z2199⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7080 u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z715,Z4674,(R Z7715 u108 108),Z715⟩,⟨(R u93 Z1489 93),Z5467,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6350,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,(R Z7274 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3732,(R Z7447 u80 80),(R u1 Z99 1)⟩,⟨(R u29 Z1056 29),Z5040,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1763,Z5693,Z1763,Z1763⟩,⟨(R u49 Z2590 49),(R Z6542 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),(R Z4126 u84 84),Z7534,(R u72 (R u68 Z392 68) 72)⟩,⟨Z1203,(R Z5197 u84 84),Z1203,Z1203⟩,⟨(R u39 Z1996 39),Z6062,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z6937 u80 80),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z548,Z4350,Z7646,Z548⟩,⟨Z1406,(R Z5356 u84 84),Z1406,Z1406⟩,⟨Z2246,Z6228,Z2246,Z2246⟩,⟨Z3209,(R Z7111 u108 108),Z3209,Z3209⟩⟩,⟨⟨Z776,Z4911,(R Z7750 u108 108),Z776⟩,⟨(R u29 Z1507 29),Z5516,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6383,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3534,Z7320,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3797,(R Z7466 u80 80),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1118,(R Z5073 u84 84),Z1118,Z1118⟩,⟨Z1823,Z5732,Z1823,Z1823⟩,⟨(R u124 Z2662 124),(R Z6576 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z459,Z4168,Z7557,Z459⟩,⟨(R u29 Z1255 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2074 72),(R Z6112 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2970 u60 60),(R Z6975 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z571,Z4470,(R Z7667 u108 108),Z571⟩,⟨Z1427,(R Z5388 u84 84),Z1427,Z1427⟩,⟨(R u45 Z2309 45),Z6270,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3372,(R Z7181 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4941 u84 84),(R Z7778 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5554,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3581,Z7364,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7411 u80 80),(R u65 Z22 65)⟩,⟨Z941,Z4970,(R Z7819 u108 108),Z941⟩,⟨(R Z1654 u128 128),Z5615,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2523 49),Z6474,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3879,Z7501,(R u72 Z275 72)⟩,⟨Z1154,(R (R Z5126 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1924,(R (R Z5782 u63 63) u127 127),Z1924,Z1924⟩,⟨(R Z2782 u120 120),(R Z6632 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z501,(R (R Z4252 u63 63) u127 127),Z7593,Z501⟩,⟨Z1344,(R (R Z5297 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2170,Z6154,Z2170,Z2170⟩,⟨(R (R Z3024 u60 60) u63 63),Z7029,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z671,Z4596,(R Z7698 u108 108),Z671⟩,⟨(R u29 Z1472 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2332 45),(R Z6316 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z7211,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R Z7432 u80 80),(R u1 Z45 1)⟩,⟨Z991,Z5007,Z991,Z991⟩,⟨Z1729,Z5656,Z1729,Z1729⟩,⟨(R u113 Z2556 113),Z6510,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4083,Z7518,(R u72 Z331 72)⟩,⟨Z1187,Z5163,Z1187,Z1187⟩,⟨Z1971,(R (R Z5868 u63 63) u127 127),Z1971,Z1971⟩,⟨(R u56 Z2843 56),Z6680,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z533,(R Z4294 u84 84),Z7625,Z533⟩,⟨Z1370,(R Z5334 u84 84),Z1370,Z1370⟩,⟨Z2229,Z6200,Z2229,Z2229⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7085,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4706 u63 63) u127 127),Z7733,(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z5474,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6362,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3498,(R Z7296 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R Z7451 u80 80),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z5046 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R (R Z5707 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6548,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z406,Z4134,(R Z7539 u108 108),Z406⟩,⟨(R u56 Z1210 56),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨(R u56 Z2859 56),Z6946,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z556,Z4382,Z7652,Z556⟩,⟨Z1410,(R Z5364 u84 84),Z1410,Z1410⟩,⟨Z2253,Z6244,Z2253,Z2253⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7128,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z783,(R (R Z4920 u63 63) u127 127),Z7755,Z783⟩,⟨(R u93 Z1527 93),Z5527,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u64 Z2452 64),Z6402,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3540,Z7338,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z3823,(R (R Z7472 u80 80) u108 108),(R u72 (R u68 Z180 68) 72)⟩,⟨Z1128,(R Z5079 u84 84),Z1128,Z1128⟩,⟨Z1830,Z5741,Z1830,Z1830⟩,⟨(R u113 Z2708 113),Z6584,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,(R (R Z4186 u63 63) u127 127),Z7567,Z472⟩,⟨(R u93 Z1292 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z6120,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,(R Z6985 u108 108),Z2979,Z2979⟩⟩,⟨⟨Z578,Z4514,(R Z7671 u108 108),Z578⟩,⟨(R Z1438 u60 60),(R Z5401 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2315 109),Z6278,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,(R Z7190 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4946 u84 84),Z7784,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,Z7383,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R Z7417 u80 80),(R u65 Z26 65)⟩,⟨Z958,Z4980,(R Z7824 u108 108),Z958⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5624 u63 63) u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2528 49),Z6480,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4050,(R Z7505 u108 108),(R u72 Z284 72)⟩,⟨Z1160,Z5139,Z1160,Z1160⟩,⟨Z1940,(R (R Z5801 u63 63) u127 127),Z1940,Z1940⟩,⟨(R Z2786 u120 120),(R Z6640 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z506,(R Z4260 u84 84),Z7601,Z506⟩,⟨Z1349,(R Z5313 u84 84),Z1349,Z1349⟩,⟨(R Z2184 u108 108),Z6170,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3034 124),(R Z7068 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z688,(R (R Z4619 u63 63) u127 127),Z7702,Z688⟩,⟨(R u29 Z1479 29),Z5454,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2336 45),(R Z6326 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,Z7248,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3715,(R (R Z7437 u80 80) u108 108),(R u68 (R u65 Z65 65) 68)⟩,⟨Z998,Z5015,Z998,Z998⟩,⟨Z1737,(R (R Z5662 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z6518,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z4098,(R Z7524 u108 108),Z343⟩,⟨Z1195,Z5176,Z1195,Z1195⟩,⟨Z1975,Z6040,Z1975,Z1975⟩,⟨(R u56 Z2847 56),Z6684,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z539,Z4314,(R Z7636 u108 108),Z539⟩,⟨Z1389,(R Z5342 u84 84),Z1389,Z1389⟩,⟨(R Z2236 u108 108),(R Z6208 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7089,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z746,(R (R Z4731 u63 63) u127 127),Z7737,Z746⟩,⟨(R u93 Z1497 93),Z5492,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6368,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3505,Z7308,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3759,(R Z7456 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1091,Z5058,Z1091,Z1091⟩,⟨(R Z1813 u103 103),Z5712,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4145,Z7543,(R u1 Z420 1)⟩,⟨(R u56 Z1219 56),Z5216,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u39 Z2035 39),Z6078,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2921 113),(R Z6952 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z561,(R (R Z4419 u63 63) u127 127),Z7656,Z561⟩,⟨Z1414,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1414,Z1414⟩,⟨(R Z2263 u60 60),Z6254,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3320,(R Z7138 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z790,Z4924,Z7763,Z790⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2457,Z6410,Z2457,Z2457⟩,⟨Z3547,Z7345,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3848,(R Z7479 u80 80),(R u1 Z195 1)⟩,⟨Z1137,Z5091,Z1137,Z1137⟩,⟨Z1850,(R (R Z5752 u63 63) u127 127),Z1850,Z1850⟩,⟨Z2734,(R Z6602 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z483,(R Z4192 u84 84),(R Z7571 u108 108),Z483⟩,⟨Z1316,Z5262,Z1316,Z1316⟩,⟨Z2133,Z6130,Z2133,Z2133⟩,⟨(R u124 Z2986 124),Z6993,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z588,Z4536,Z7676,Z588⟩,⟨(R u124 Z1443 124),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),(R Z6294 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3412,(R (R Z7195 u80 80) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z904,Z4953,Z7789,Z904⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),Z6451,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3595,Z7390,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7402 u80 80),(R u1 Z5 1)⟩,⟨Z928,Z4959,(R Z7799 u108 108),Z928⟩,⟨(R u64 Z1616 64),Z5602,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u113 Z2514 113),Z6460,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3857,Z7490,Z244⟩,⟨Z1143,Z5108,Z1143,Z1143⟩,⟨(R u68 Z1860 68),(R (R Z5760 u63 63) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2759,Z6612,Z2759,Z2759⟩⟩,⟨⟨Z492,Z4214,Z7583,Z492⟩,⟨Z1328,Z5272,Z1328,Z1328⟩,⟨Z2151,Z6140,Z2151,Z2151⟩,⟨Z2992,(R Z7002 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4566,Z7689,(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1452 124),Z5424,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2324 109),(R Z6304 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3430,Z7203,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R Z7424 u80 80),(R u65 Z34 65)⟩,⟨Z980,Z4996,Z7844,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6496,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4060 u84 84),Z7510,(R u72 Z289 72)⟩,⟨Z1171,(R (R Z5147 u63 63) u127 127),Z1171,Z1171⟩,⟨Z1948,(R (R Z5816 u63 63) u127 127),Z1948,Z1948⟩,⟨(R (R Z2835 u120 120) u127 127),Z6660,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z511,(R Z4275 u84 84),Z7608,Z511⟩,⟨Z1356,(R Z5320 u84 84),Z1356,Z1356⟩,⟨Z2189,Z6184,Z2189,Z2189⟩,⟨(R u124 Z3087 124),(R Z7074 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z695,(R (R Z4670 u63 63) u127 127),(R Z7712 u108 108),Z695⟩,⟨(R u93 Z1486 93),Z5462,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R Z6336 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3472,Z7259,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R Z7444 u80 80),(R u65 Z70 65)⟩,⟨(R Z1010 u4 4),(R (R Z5028 u63 63) u127 127),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1760,Z5675,Z1760,Z1760⟩,⟨(R u49 Z2587 49),Z6536,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z4119 u63 63) u127 127),Z7531,(R u72 (R u68 Z386 68) 72)⟩,⟨Z1200,(R (R Z5192 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u39 Z1986 39),Z6054,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u56 Z2852 56),(R Z6932 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z545,Z4336,Z7643,Z545⟩,⟨Z1396,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1396,Z1396⟩,⟨Z2241,Z6219,Z2241,Z2241⟩,⟨(R Z3206 u128 128),(R Z7100 u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4907,Z7745,(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R Z6374 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3530,Z7315,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7463 u80 80),(R u65 Z128 65)⟩,⟨Z1111,Z5067,Z1111,Z1111⟩,⟨Z1819,Z5720,Z1819,Z1819⟩,⟨Z2628,(R Z6573 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z4162,(R Z7549 u108 108),(R u65 Z446 65)⟩,⟨(R u72 Z1241 72),(R (R Z5234 u63 63) u127 127),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u56 Z2047 56),Z6092,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,Z6971,Z2965,Z2965⟩⟩,⟨⟨Z566,(R (R Z4466 u63 63) u127 127),Z7662,Z566⟩,⟨Z1421,(R Z5380 u84 84),Z1421,Z1421⟩,⟨(R u45 Z2300 45),Z6264,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,Z7159,Z3328,Z3328⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4936 u63 63) u127 127),Z7773,(R Z802 u8 8)⟩,⟨(R u93 Z1536 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6420,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3572,Z7356,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7406 u80 80),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R (R Z4965 u63 63) u127 127),Z7808,(R Z933 u84 84)⟩,⟨(R u64 Z1626 64),Z5610,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2519 113),(R Z6468 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3874,Z7495,(R Z268 u8 8)⟩,⟨Z1147,Z5116,Z1147,Z1147⟩,⟨(R u109 Z1905 109),Z5774,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z6620,Z2778,Z2778⟩⟩,⟨⟨Z498,Z4236,(R Z7590 u108 108),Z498⟩,⟨Z1335,Z5283,Z1335,Z1335⟩,⟨Z2158,Z6148,Z2158,Z2158⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z7016 u108 108),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4587 u63 63) u127 127),Z7693,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),Z5432,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z6311 u80 80),Z2329,Z2329⟩,⟨Z3454,(R Z7208 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R Z7429 u80 80),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z5003,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5652 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6504,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4078,(R Z7515 u108 108),(R Z321 u8 8)⟩,⟨Z1180,(R (R Z5156 u63 63) u127 127),Z1180,Z1180⟩,⟨Z1966,(R (R Z5852 u63 63) u127 127),Z1966,Z1966⟩,⟨(R (R Z2839 u103 103) u127 127),Z6674,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z519,(R Z4288 u84 84),(R Z7615 u108 108),Z519⟩,⟨Z1360,(R Z5329 u84 84),Z1360,Z1360⟩,⟨Z2209,Z6194,Z2209,Z2209⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7082,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z718 u80 80),Z4676,Z7723,(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),Z5468,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6354,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3493,Z7279,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R Z7448 u80 80),(R u1 Z100 1)⟩,⟨(R u29 Z1057 29),(R (R Z5041 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,(R (R Z5697 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2591 49),(R Z6543 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z395 72),(R Z4128 u84 84),Z7535,(R u72 Z395 72)⟩,⟨(R u56 Z1205 56),(R Z5198 u84 84),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1998 39),Z6064,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2856 56),(R Z6938 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z550,Z4362,Z7647,Z550⟩,⟨Z1407,(R Z5358 u84 84),Z1407,Z1407⟩,⟨Z2247,(R Z6234 u80 80),Z2247,Z2247⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7112,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z778,Z4914,(R Z7751 u108 108),Z778⟩,⟨(R u29 Z1508 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z6386,Z2435,Z2435⟩,⟨Z3536,Z7334,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3799,(R (R Z7468 u80 80) u108 108),(R u72 (R u68 Z174 68) 72)⟩,⟨Z1119,(R Z5074 u84 84),Z1119,Z1119⟩,⟨Z1824,Z5733,Z1824,Z1824⟩,⟨(R u124 Z2668 124),Z6578,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z460,Z4170,Z7558,Z460⟩,⟨(R u93 Z1281 93),Z5248,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6114,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2972 u60 60),Z6976,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z572,(R (R Z4510 u63 63) u127 127),(R Z7668 u108 108),Z572⟩,⟨Z1430,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1430,Z1430⟩,⟨(R u45 Z2312 45),Z6272,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,Z7184,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4942 u84 84),(R Z7779 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z5557,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),Z6428,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3582,(R Z7377 u108 108),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z7412 u80 80),(R u65 Z23 65)⟩,⟨Z942,Z4974,(R Z7820 u108 108),Z942⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5616 u63 63) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2524 49),Z6476,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3881,Z7502,(R u72 Z276 72)⟩,⟨Z1155,Z5127,Z1155,Z1155⟩,⟨Z1931,(R (R Z5788 u63 63) u127 127),Z1931,Z1931⟩,⟨(R Z2783 u120 120),(R Z6634 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z502,(R Z4254 u84 84),Z7594,Z502⟩,⟨Z1345,(R (R Z5302 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2179,Z6156,Z2179,Z2179⟩,⟨(R u124 Z3028 124),Z7039,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z682,Z4602,Z7699,Z682⟩,⟨(R u29 Z1473 29),Z5444,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R Z6318 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,Z7223,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3708,(R Z7434 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z993,Z5010,Z993,Z993⟩,⟨Z1734,Z5657,Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z6512,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4088,Z7519,(R u72 Z332 72)⟩,⟨Z1191,(R (R Z5164 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1972,Z6030,Z1972,Z1972⟩,⟨(R u56 Z2844 56),Z6681,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z534,(R Z4296 u84 84),Z7633,Z534⟩,⟨Z1380,(R Z5335 u84 84),Z1380,Z1380⟩,⟨Z2232,Z6202,Z2232,Z2232⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7086,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z722,(R (R Z4707 u63 63) u127 127),(R Z7734 u108 108),Z722⟩,⟨(R u93 Z1494 93),Z5476,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),Z6365,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3500,(R Z7298 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R Z7453 u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z5050 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z5708,Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6550,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4136,Z7540,(R u1 Z408 1)⟩,⟨Z1212,Z5208,Z1212,Z1212⟩,⟨(R u39 Z2031 39),Z6072,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6948,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z557,Z4386,(R Z7653 u108 108),Z557⟩,⟨Z1411,(R Z5366 u84 84),Z1411,Z1411⟩,⟨Z2255,Z6246,Z2255,Z2255⟩,⟨Z3317,(R Z7130 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z784,(R Z4921 u84 84),Z7759,Z784⟩,⟨(R u93 Z1528 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2453,Z6404,Z2453,Z2453⟩,⟨Z3542,Z7339,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3830,(R Z7475 u80 80),(R u68 Z182 68)⟩,⟨Z1131,(R Z5081 u84 84),Z1131,Z1131⟩,⟨Z1832,(R (R Z5742 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u113 Z2713 113),Z6586,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,(R (R Z4187 u63 63) u127 127),Z7568,Z475⟩,⟨(R u93 Z1293 93),Z5258,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6122,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2983 124),Z6986,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z581,Z4516,Z7673,Z581⟩,⟨(R Z1439 u60 60),(R (R (R Z5402 u63 63) u84 84) u127 127),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2316 109),Z6280,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,(R Z7191 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z883,(R Z4947 u84 84),Z7785,Z883⟩,⟨(R u93 Z1580 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,Z7384,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R Z7418 u80 80),(R u65 Z27 65)⟩,⟨Z959,Z4981,(R Z7825 u108 108),Z959⟩,⟨Z1659,Z5632,Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6484,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4052,Z7506,(R u72 Z285 72)⟩,⟨Z1165,Z5141,Z1165,Z1165⟩,⟨Z1943,Z5802,Z1943,Z1943⟩,⟨Z2787,(R Z6644 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z507,(R Z4262 u84 84),Z7602,Z507⟩,⟨Z1352,(R Z5314 u84 84),Z1352,Z1352⟩,⟨(R Z2185 u108 108),Z6172,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3035 124),(R Z7069 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z689,(R (R Z4620 u63 63) u127 127),(R Z7705 u108 108),Z689⟩,⟨(R u29 Z1481 29),Z5455,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2337 45),(R Z6328 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,(R Z7250 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R Z7438 u80 80),(R u65 Z66 65)⟩,⟨Z1000,Z5016,Z1000,Z1000⟩,⟨Z1749,Z5663,Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z6519,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4102,Z7525,(R Z352 u103 103)⟩,⟨Z1196,(R (R Z5177 u63 63) u127 127),Z1196,Z1196⟩,⟨Z1976,(R Z6042 u80 80),Z1976,Z1976⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6692,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z541,Z4316,Z7637,Z541⟩,⟨Z1391,(R Z5343 u84 84),Z1391,Z1391⟩,⟨(R Z2237 u108 108),Z6210,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3158,Z7090,Z3158,Z3158⟩⟩,⟨⟨Z747,(R (R Z4732 u63 63) u127 127),(R Z7741 u108 108),Z747⟩,⟨(R u93 Z1498 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6369,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,Z7311,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R Z7457 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,Z5059,Z1095,Z1095⟩,⟨(R Z1814 u103 103),Z5715,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z6558,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4146,Z7544,(R u1 Z421 1)⟩,⟨(R Z1222 u8 8),Z5220,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6080,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2928 113),Z6953,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,Z4422,Z7657,Z562⟩,⟨Z1415,(R Z5373 u84 84),Z1415,Z1415⟩,⟨(R Z2266 u60 60),Z6256,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3323,Z7139,Z3323,Z3323⟩⟩,⟨⟨Z793,Z4926,Z7764,Z793⟩,⟨(R u93 Z1532 93),Z5540,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6412,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3563,Z7347,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3850,(R Z7481 u80 80),(R u65 Z221 65)⟩,⟨Z1138,Z5093,Z1138,Z1138⟩,⟨(R u68 Z1851 68),Z5754,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2748 56),(R Z6604 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z486,Z4194,Z7572,Z486⟩,⟨Z1321,Z5263,Z1321,Z1321⟩,⟨Z2136,Z6132,Z2136,Z2136⟩,⟨(R u124 Z2987 124),(R Z6994 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4550 u63 63) u127 127),Z7678,(R u68 Z593 68)⟩,⟨Z1445,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1445,Z1445⟩,⟨(R u109 Z2320 109),(R Z6298 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3413,(R Z7197 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z906,Z4954,Z7791,Z906⟩,⟨(R u93 Z1591 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2510 113),Z6452,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,(R Z7398 u80 80),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7403 u80 80),(R u1 Z9 1)⟩,⟨(R Z930 u84 84),Z4960,(R Z7800 u108 108),(R Z930 u84 84)⟩,⟨Z1623,Z5603,Z1623,Z1623⟩,⟨(R u113 Z2515 113),Z6462,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3861,Z7492,Z247⟩,⟨Z1144,Z5110,Z1144,Z1144⟩,⟨(R u68 Z1863 68),Z5768,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2768,Z6614,Z2768,Z2768⟩⟩,⟨⟨Z495,Z4215,Z7584,Z495⟩,⟨Z1329,(R (R Z5276 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2152,(R Z6142 u108 108),Z2152,Z2152⟩,⟨Z2997,Z7003,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4568,(R Z7690 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1455 124),Z5426,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2325 109),(R Z6306 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,Z7204,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3679,(R Z7425 u80 80),Z35⟩,⟨(R Z983 u84 84),Z4997,Z7846,(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5642 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6498,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z298,Z4062,Z7512,Z298⟩,⟨Z1172,Z5148,Z1172,Z1172⟩,⟨Z1950,(R (R Z5842 u63 63) u127 127),Z1950,Z1950⟩,⟨(R (R Z2836 u103 103) u120 120),Z6662,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z512,(R Z4276 u84 84),(R Z7612 u108 108),Z512⟩,⟨Z1357,(R Z5322 u84 84),Z1357,Z1357⟩,⟨Z2197,Z6186,Z2197,Z2197⟩,⟨(R u124 Z3093 124),(R (R Z7075 u80 80) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z696,(R (R Z4671 u63 63) u127 127),(R Z7713 u108 108),Z696⟩,⟨(R u93 Z1487 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R Z6342 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,Z7268,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R Z7445 u80 80),(R u65 Z71 65)⟩,⟨Z1042,Z5036,Z1042,Z1042⟩,⟨Z1761,(R (R Z5679 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u49 Z2588 49),Z6538,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z389 72),(R (R Z4120 u63 63) u127 127),(R Z7532 u108 108),(R u72 Z389 72)⟩,⟨Z1201,(R Z5193 u84 84),Z1201,Z1201⟩,⟨(R u39 Z1987 39),Z6056,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2853 56),(R Z6934 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z546,Z4342,Z7644,Z546⟩,⟨Z1400,(R Z5353 u84 84),Z1400,Z1400⟩,⟨Z2243,Z6220,Z2243,Z2243⟩,⟨(R Z3207 u128 128),Z7108,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4908,(R Z7748 u108 108),(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),Z5511,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z6378,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,Z7316,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R Z7464 u80 80),(R u65 Z129 65)⟩,⟨Z1114,Z5068,Z1114,Z1114⟩,⟨Z1820,Z5723,Z1820,Z1820⟩,⟨(R u56 Z2647 56),(R Z6574 u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4164,(R Z7550 u108 108),(R u65 Z447 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5241,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u72 Z2069 72),Z6106,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2968 u60 60),Z6972,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z568,(R (R Z4467 u63 63) u127 127),Z7663,Z568⟩,⟨Z1424,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1424,Z1424⟩,⟨(R u45 Z2302 45),(R Z6266 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,Z7165,Z3335,Z3335⟩⟩,⟨⟨(R Z803 u8 8),(R Z4937 u84 84),(R Z7776 u108 108),(R Z803 u8 8)⟩,⟨Z1553,Z5552,Z1553,Z1553⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z6422 u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3574,Z7357,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7407 u80 80),(R u65 Z19 65)⟩,⟨Z934,Z4968,Z7810,Z934⟩,⟨Z1627,Z5611,Z1627,Z1627⟩,⟨(R u113 Z2521 113),Z6470,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3875,Z7496,(R Z269 u8 8)⟩,⟨Z1148,Z5121,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z5778 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,Z6624,Z2780,Z2780⟩⟩,⟨⟨Z499,(R (R Z4250 u63 63) u127 127),Z7591,Z499⟩,⟨Z1342,(R (R Z5284 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2159,Z6150,Z2159,Z2159⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z7017 u108 108),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4588 u63 63) u127 127),Z7694,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z5434,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R Z6312 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,Z7209,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R Z7430 u80 80),(R u1 Z43 1)⟩,⟨Z988,Z5005,Z988,Z988⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z6506 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4080,Z7516,(R u72 Z328 72)⟩,⟨Z1181,Z5158,Z1181,Z1181⟩,⟨Z1967,(R (R Z5856 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u56 Z2841 56),Z6676,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z522,(R Z4290 u84 84),Z7623,Z522⟩,⟨Z1368,(R Z5330 u84 84),Z1368,Z1368⟩,⟨Z2210,Z6196,Z2210,Z2210⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7083,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4690 u63 63) u127 127),Z7724,(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),Z5471,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z6358,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3495,Z7285,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R Z7449 u80 80),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z5042,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1770 39),Z5700,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2602 113),(R Z6544 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z4130,Z7536,(R u72 (R u68 Z398 68) 72)⟩,⟨Z1206,(R Z5202 u84 84),Z1206,Z1206⟩,⟨(R u39 Z1999 39),Z6066,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6941 u80 80),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z551,(R (R Z4366 u63 63) u127 127),Z7648,Z551⟩,⟨Z1408,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1408,Z1408⟩,⟨Z2249,Z6238,Z2249,Z2249⟩,⟨(R u64 (R u56 Z3279 56) 64),Z7118,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨Z780,Z4915,(R Z7752 u108 108),Z780⟩,⟨(R u29 Z1509 29),Z5522,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2442,Z6387,Z2442,Z2442⟩,⟨Z3538,(R Z7336 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3800,(R (R Z7469 u80 80) u108 108),(R u68 Z176 68)⟩,⟨Z1121,(R Z5077 u84 84),Z1121,Z1121⟩,⟨Z1826,Z5736,Z1826,Z1826⟩,⟨(R (R Z2677 u84 84) u120 120),Z6580,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z462,Z4172,Z7559,Z462⟩,⟨(R u93 Z1286 93),Z5252,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z6116,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2973 124),Z6979,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z575,(R (R Z4511 u63 63) u127 127),(R Z7669 u108 108),Z575⟩,⟨Z1434,(R Z5397 u84 84),Z1434,Z1434⟩,⟨(R u109 Z2313 109),Z6274,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R Z7188 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4943 u84 84),Z7782,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z6430,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3585,(R Z7378 u108 108),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R Z7415 u80 80),(R u65 Z24 65)⟩,⟨Z943,Z4977,(R Z7821 u108 108),Z943⟩,⟨(R (R Z1656 u80 80) u128 128),Z5620,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2525 49),Z6478,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3902,Z7503,(R u72 Z277 72)⟩,⟨Z1156,(R (R Z5137 u63 63) u127 127),Z1156,Z1156⟩,⟨Z1936,Z5797,Z1936,Z1936⟩,⟨(R Z2784 u120 120),(R Z6636 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z503,(R Z4256 u84 84),(R Z7598 u108 108),Z503⟩,⟨Z1347,(R (R Z5306 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2182,Z6162,Z2182,Z2182⟩,⟨(R u124 Z3029 124),Z7054,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z685,Z4603,Z7700,Z685⟩,⟨(R u29 Z1474 29),Z5449,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2334 45),(R Z6319 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,Z7234,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,(R Z7435 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨Z994,(R (R Z5011 u63 63) u127 127),Z994,Z994⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6514,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4094,Z7522,(R u72 Z334 72)⟩,⟨Z1192,Z5172,Z1192,Z1192⟩,⟨Z1973,Z6032,Z1973,Z1973⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6682,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z536,(R Z4306 u84 84),Z7634,Z536⟩,⟨Z1381,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1381,Z1381⟩,⟨Z2233,Z6204,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7087,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,(R (R Z4708 u63 63) u127 127),Z7735,Z724⟩,⟨(R u93 Z1495 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6366,Z2382,Z2382⟩,⟨Z3501,(R (R Z7300 u80 80) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R (R Z7454 u80 80) u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u93 Z1083 93),(R (R Z5056 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,Z5710,Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4138,Z7541,(R u1 Z414 1)⟩,⟨(R u56 Z1214 56),Z5211,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u39 Z2032 39),(R Z6074 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2895 49),Z6950,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z559,Z4396,Z7654,Z559⟩,⟨Z1412,(R Z5367 u84 84),Z1412,Z1412⟩,⟨Z2257,Z6248,Z2257,Z2257⟩,⟨Z3318,Z7131,Z3318,Z3318⟩⟩,⟨⟨Z787,Z4922,Z7760,Z787⟩,⟨(R u93 Z1529 93),Z5533,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2454 64),Z6406,(R u64 Z2454 64),(R u64 Z2454 64)⟩,⟨Z3543,Z7340,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3843,(R Z7476 u80 80),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1133,(R Z5083 u84 84),Z1133,Z1133⟩,⟨Z1835,Z5745,Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z6588,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,(R (R Z4188 u63 63) u127 127),Z7569,Z478⟩,⟨Z1304,Z5259,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z6124,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2984 124),Z6987,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z584,Z4520,Z7674,Z584⟩,⟨Z1440,(R Z5403 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6284,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,(R Z7192 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z894,(R (R (R Z4951 u63 63) u84 84) u127 127),Z7787,Z894⟩,⟨(R u93 Z1581 93),(R (R Z5580 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6440,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3593,Z7386,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7419 u80 80),(R u65 Z28 65)⟩,⟨Z960,Z4986,(R Z7828 u108 108),Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5633,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6486,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z286 72),Z4054,Z7507,(R u72 Z286 72)⟩,⟨Z1167,Z5142,Z1167,Z1167⟩,⟨Z1945,(R (R Z5806 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6654,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z508,(R Z4270 u84 84),(R Z7605 u108 108),Z508⟩,⟨Z1353,(R Z5316 u84 84),Z1353,Z1353⟩,⟨(R Z2186 u108 108),(R Z6174 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3051 u127 127),(R Z7070 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z692,Z4652,Z7707,Z692⟩,⟨(R u29 Z1483 29),Z5457,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),(R Z6330 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3469,Z7251,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R Z7439 u80 80),(R u65 Z67 65)⟩,⟨Z1002,(R (R Z5020 u63 63) u127 127),Z1002,Z1002⟩,⟨Z1753,Z5666,Z1753,Z1753⟩,⟨(R u49 Z2578 49),Z6524,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4104,Z7526,(R u72 (R u68 Z380 68) 72)⟩,⟨Z1197,(R (R Z5182 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u39 Z1981 39),Z6046,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6694,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z542,Z4322,Z7638,Z542⟩,⟨Z1392,(R Z5345 u84 84),Z1392,Z1392⟩,⟨(R Z2238 u108 108),Z6212,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3169 64),Z7091,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z748,Z4904,Z7742,Z748⟩,⟨(R u93 Z1499 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6370,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3512,Z7312,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R Z7459 u80 80),(R u65 Z125 65)⟩,⟨Z1101,Z5062,Z1101,Z1101⟩,⟨Z1815,(R (R Z5716 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6560,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4148,(R Z7546 u108 108),(R u65 Z434 65)⟩,⟨Z1229,(R (R Z5221 u63 63) u127 127),Z1229,Z1229⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6082,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u113 Z2933 113),Z6954,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,Z4448,Z7658,Z563⟩,⟨Z1416,(R Z5375 u84 84),Z1416,Z1416⟩,⟨(R Z2267 u60 60),Z6258,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3324,(R Z7152 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z796,Z4927,(R Z7769 u108 108),Z796⟩,⟨(R u93 Z1533 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6414,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3564,Z7348,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3852,(R Z7484 u80 80),(R u65 Z226 65)⟩,⟨Z1139,Z5097,Z1139,Z1139⟩,⟨(R u68 Z1854 68),Z5755,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2749 56),Z6606,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z488,Z4196,Z7573,Z488⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨Z2138,Z6134,Z2138,Z2138⟩,⟨(R u124 Z2988 124),Z6995,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z594,(R (R Z4551 u63 63) u127 127),Z7679,Z594⟩,⟨(R u124 Z1446 124),Z5420,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),(R Z6300 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R Z7199 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z907,Z4955,Z7792,Z907⟩,⟨(R u93 Z1593 93),Z5598,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6454,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,(R Z7399 u80 80),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33197 ok33197)
