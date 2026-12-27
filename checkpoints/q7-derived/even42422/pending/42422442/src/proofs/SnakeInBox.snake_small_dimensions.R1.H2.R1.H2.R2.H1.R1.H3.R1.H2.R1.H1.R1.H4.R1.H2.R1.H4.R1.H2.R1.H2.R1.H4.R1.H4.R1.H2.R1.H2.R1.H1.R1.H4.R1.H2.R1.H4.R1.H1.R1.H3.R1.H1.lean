import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s36164 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277079) (lf 6789140487533087719438) (lf 155653)) (node (lf 85837127663780156267462668) (lf 1008906383028650038) (lf 9076734929752535203888) (lf 85837127663780156267462668)) (node (lf 12953526455) (lf 112160789856286) (lf 12953526455) (lf 12953526455)) (node (lf 1007691) (lf 134150821412896) (lf 1007691) (lf 1007691))) (node (node (lf 1122313) (lf 3342663) (lf 8707745989688981749780) (lf 1122313)) (node (lf 819750800901554310) (lf 85771570872336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17114325167) (lf 9371909855430677545006) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1071957876786708536) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3506559) (lf 747687700647411744) (lf 96217938911371)) (node (lf 34637770711055) (lf 10603446296) (lf 34637770711055) (lf 34637770711055)) (node (lf 630859) (lf 139652204838996) (lf 630859) (lf 630859)) (node (lf 909419) (lf 8707529810309797806088) (lf 909419) (lf 909419))) (node (node (lf 99516339626131) (lf 963856087936163868) (lf 7305703376888051138596) (lf 99516339626131)) (node (lf 64325255864357) (lf 6715425576528734748700) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 1130504671069667342) (lf 6510223377) (lf 6510223377)) (node (lf 9372058511608756486326) (lf 8707754990291166740488) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335435) (lf 3490079) (lf 7674737325460087685134) (lf 1335435)) (node (lf 855771350710796430) (lf 139646433034307) (lf 8707755016679445807160) (lf 855771350710796430)) (node (lf 1548467) (lf 819749695013699628) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 792724804284579878) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885787659) (lf 3391829) (lf 738672804677025814) (lf 2885787659)) (node (lf 3288637449) (lf 8264925050528321617936) (lf 3288637449) (lf 3288637449)) (node (lf 565315) (lf 12080185396) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1044943975603830854) (lf 16443580645) (lf 16443580645))) (node (node (lf 26940249612303) (lf 107212047974416) (lf 1071947978161569824) (lf 26940249612303)) (node (lf 7010555477762724118670) (lf 864790088797028376) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323595) (lf 1130494775062216712) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976913) (lf 747672307484590088) (lf 7449976913) (lf 7449976913))) (node (node (lf 30238650343447) (lf 819744752982736926) (lf 8560226089090658467876) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 105563585773596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 137998641659924) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 7674512144379207122956) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 7674521155976508391444) (lf 9463472261)) (node (lf 35736342732825) (lf 1144030862041055299) (lf 9076734940747651481668) (lf 35736342732825)) (node (lf 4362575925) (lf 8265105209906579554348) (lf 4362575925) (lf 4362575925)) (node (lf 794719) (lf 1098969578946330662) (lf 794719) (lf 794719))) (node (node (lf 81000834017453136398098436) (lf 3375457) (lf 6789149499130388987926) (lf 81000834017453136398098436)) (node (lf 11745452171) (lf 9371810759746200797200) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276964839618) (lf 963870381587365942) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7986798631) (lf 1130538760359821392) (lf 7986798631) (lf 7986798631))) (node (node (lf 97316511015049) (lf 98966985670680) (lf 1098979471933243424) (lf 97316511015049)) (node (lf 4362477613) (lf 1144019866924613656) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 1130534357481406472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7047094321) (lf 8560027915313891016712) (lf 7047094321) (lf 7047094321))) (node (node (lf 963870385950048390) (lf 783720904101576748) (lf 8707691956389057855526) (lf 963870385950048390)) (node (lf 101717107957911) (lf 6420241643651337650206) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672326) (lf 792718756635082774) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 8560027917512914272268) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 7674584206371291693076) (lf 2617368583)) (node (lf 1466531) (lf 810727101253746704) (lf 8781695128555888640080) (lf 1466531)) (node (lf 4362592287) (lf 8265006131814288850990) (lf 4362592287) (lf 4362592287)) (node (lf 6510223393) (lf 1071953478740197424) (lf 6510223393) (lf 6510223393))) (node (node (lf 7526974222789667537028) (lf 3277173) (lf 8560172038198548529174) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 810733698323546136) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 117660629778496) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 6493884492663606050824) (lf 7449976939) (lf 7449976939))) (node (node (lf 82814444134824463330082835) (lf 1597464) (lf 1107999865461932064) (lf 82814444134824463330082835)) (node (lf 97318457409680) (lf 6420178592157042720796) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510223437) (lf 1130517865075179532) (lf 6510223437) (lf 6510223437)) (node (lf 16443416757) (lf 9002803816279254106120) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428900450345582600) (lf 11677491246) (lf 9076626843361478115376) (lf 10330428900450345582600)) (node (lf 9076626847213796245654) (lf 819741998432305182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 96767425511456) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 675618011578810382) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3424537) (lf 8560027918612425900046) (lf 548883)) (node (lf 990878240020267148) (lf 918841539252813888) (lf 9076843016143592292400) (lf 990878240020267148)) (node (lf 499763) (lf 9371909846634584522782) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 792723704772952100) (lf 1810635) (lf 1810635))) (node (node (lf 1677860873) (lf 3375437) (lf 8560181044298291658772) (lf 1677860873)) (node (lf 8486322024707295297670) (lf 7084261372214724771856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 7084369478396991160372) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 1130538758749208632) (lf 1990819) (lf 1990819))) (node (node (lf 783705509597364358) (lf 878287698908119056) (lf 891802890870751264) (lf 783705509597364358)) (node (lf 91277957880799342247591950) (lf 918828887084204056) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1053954476615417994) (lf 139653010145376) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735147) (lf 675614713043927048) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525670533) (lf 10940022812) (lf 7305739405685070168100) (lf 117108525670533)) (node (lf 101716973740197) (lf 8264952078723155656732) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734800) (lf 1130512367651176462) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023657) (lf 8560226073697495678984) (lf 2023657) (lf 2023657)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 8781587005880947834894) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 963882483530252364) (lf 8781587028970692018232) (lf 8191210140077751713934)) (node (lf 1564851) (lf 7896071249239915102252) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 882796796832153638) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624270987) (lf 3408215) (lf 882787994900365334) (lf 13624270987)) (node (lf 7046733833) (lf 810727102596153360) (lf 7046733833) (lf 7046733833)) (node (lf 1614019) (lf 7896161325630509187124) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1071965573368102982) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 1008885487811190800) (lf 891809487940616224) (lf 44531361882121)) (node (lf 8781505959783715618958) (lf 12080021528) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 1130504670667014152) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449944113) (lf 891787497707929608) (lf 7449944113) (lf 7449944113))) (node (node (lf 84022336846697872777953286) (lf 878307491057238046) (lf 9076734923155465437220) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 10469572636) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916741) (lf 882790749048438804) (lf 14295916741) (lf 14295916741)) (node (lf 115457101795695841518534718) (lf 828739301008474124) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 738671705165398036) (lf 10000375941)) (node (lf 53330676293661) (lf 1144031961552699459) (lf 8781713136357328388164) (lf 53330676293661)) (node (lf 4094074909) (lf 139649520484396) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 828759098861748272) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049483) (lf 3514795) (lf 7305703369191469744150) (lf 95118293049483)) (node (lf 59926672416805) (lf 9664266256) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172895966150788) (lf 112162400469046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 1130534363923857512) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 100060054863896) (lf 1044942872669356064) (lf 114908697043081)) (node (lf 4362477613) (lf 589848) (lf 4362477613) (lf 4362477613)) (node (lf 6376005647) (lf 1130484879725854732) (lf 6376005647) (lf 6376005647)) (node (lf 16443662547) (lf 7305658325498614562824) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 918828892922937388) (lf 8560181054193896308774) (lf 31337759301653)) (node (lf 135802505339063) (lf 6715398556030482104350) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104422856248573974) (lf 1130511268676403222) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227907) (lf 8560081960708442816524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 7674638249566820237332) (lf 4765048839)) (node (lf 99517413499013) (lf 954842291477086224) (lf 8781713156148537688168) (lf 99517413499013)) (node (lf 8523341879) (lf 954858784151896110) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 1107982275759226928) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7527046286980976582788) (lf 3211639) (lf 8560181045397803286550) (lf 7527046286980976582788)) (node (lf 130303739076749) (lf 963856087935844376) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 13690830920) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 639585916024897544) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 878288799225069596) (lf 1071986461069115424) (lf 12013723795)) (node (lf 1466419) (lf 7822131141761518780444) (lf 1466419) (lf 1466419)) (node (lf 663625) (lf 1071941932861472780) (lf 663625) (lf 663625)) (node (lf 69826975031351) (lf 8560117987306438590472) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286299) (lf 918833290969448500) (lf 8707746005082144538672) (lf 1286299)) (node (lf 35737953558581) (lf 9371765731446508404766) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761493) (lf 107762541953056) (lf 1761493) (lf 1761493)) (node (lf 3293453) (lf 8781325797102559870990) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 6789194530728616263694) (lf 1204357)) (node (lf 1302559) (lf 12885450816) (lf 7305793459875714990136) (lf 1302559)) (node (lf 516147) (lf 7084333445201925619756) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 891802896575283236) (lf 1827019) (lf 1827019))) (node (node (lf 79791760533807327459983364) (lf 3539277) (lf 8560226080294565445652) (lf 79791760533807327459983364)) (node (lf 7046750245) (lf 9371657637358869921808) (lf 7046750245) (lf 7046750245)) (node (lf 106115691389105) (lf 9371765743541136310324) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 1130517868833275972) (lf 7852597349) (lf 7852597349))) (node (node (lf 1187857) (lf 878296495001272336) (lf 1071946878649925664) (lf 1187857)) (node (lf 97318524510351) (lf 1144008871808172056) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162573) (lf 698139315229851656) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017663206) (lf 7231799291609604079624) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 954848892909928580) (lf 1144021518205829148) (lf 7305793448880598712356) (lf 954848892909928580)) (node (lf 103916265447573) (lf 7822239228152575868956) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 1130531059349127182) (lf 5839151123) (lf 5839151123)) (node (lf 16443580601) (lf 9076734907762302648328) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483101701) (lf 3424553) (lf 8781713106670514438158) (lf 2483101701)) (node (lf 53328528793629) (lf 13691805772) (lf 9076861034940148318264) (lf 53328528793629)) (node (lf 1466539) (lf 963864884029227052) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 936839992360697894) (lf 15101305045) (lf 15101305045))) (node (node (lf 42333143932939) (lf 3539287) (lf 1062931982679539734) (lf 42333143932939)) (node (lf 7046897673) (lf 7084369458605781860368) (lf 7046897673) (lf 7046897673)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1044949473161969744) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398537) (lf 1143993478645571600) (lf 1071953475719790624) (lf 44533509398537)) (node (lf 26941189365777) (lf 1008906378532012056) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629957) (lf 1130512367248523272) (lf 130306960629957) (lf 130306960629957)) (node (lf 893033) (lf 1071931485487104008) (lf 893033) (lf 893033))) (node (node (lf 100615985488019) (lf 963857187447791646) (lf 9076861023945032040484) (lf 100615985488019)) (node (lf 65424633159703) (lf 112160655638556) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416773) (lf 1044920335634071572) (lf 16443416773) (lf 16443416773)) (node (lf 1148555360443547838) (lf 1062926485121400844) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 936830091722489876) (lf 13221666949)) (node (lf 53330676293649) (lf 15033983072) (lf 8781587036667273412678) (lf 53330676293649)) (node (lf 12953559197) (lf 7084369475098456277038) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 891809493645049904) (lf 8523603999) (lf 8523603999))) (node (node (lf 112709673787525) (lf 3260771) (lf 9076590800270807924758) (lf 112709673787525)) (node (lf 90673421184014633310388236) (lf 8265096187314162008080) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839052807) (lf 117659958689846) (lf 5839052807) (lf 5839052807)) (node (lf 16040911015) (lf 1130538761970434152) (lf 16040911015) (lf 16040911015))) (node (node (lf 936828446616682632) (lf 112161125400600) (lf 936857579513495584) (lf 936828446616682632)) (node (lf 401425) (lf 1144030862041055256) (lf 401425) (lf 401425)) (node (lf 12322920488879407054918) (lf 1130494775330652172) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9224480056519836713138) (lf 8781397851398063046664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143619751945) (lf 11543273516) (lf 8781713119864653971494) (lf 18143619751945)) (node (lf 100617327796375) (lf 8264925058224903012382) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134423) (lf 1130531059885998102) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 8707754992490189996044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 7231952420594004721684) (lf 13355786375)) (node (lf 1026915284114751620) (lf 5829873768000938803216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 1144009971320029230) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 891813891691561016) (lf 1925349) (lf 1925349))) (node (node (lf 3154255887) (lf 3342711) (lf 8560226081394077073430) (lf 3154255887)) (node (lf 8707709976289488486540) (lf 774706000279355416) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 15033172040) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497500845) (lf 666607513789169672) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29138736029715) (lf 810737553593761820) (lf 6494001601647080685604) (lf 29138736029715)) (node (lf 12148170899) (lf 9371657643955939688476) (lf 12148170899) (lf 12148170899)) (node (lf 663569) (lf 85221680873486) (lf 663569) (lf 663569)) (node (lf 113039213249465437307715638) (lf 7305793433487435923464) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1286173) (lf 12080930868) (lf 8560181059691454447664) (lf 1286173)) (node (lf 35737953558553) (lf 7896071241543333707806) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 114359611818016) (lf 778333) (lf 778333)) (node (lf 3408145) (lf 882783596853854222) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 8707655914397899292686) (lf 1204359)) (node (lf 86441664369572614550798358) (lf 589859) (lf 8781532985775163473976) (lf 86441664369572614550798358)) (node (lf 417819) (lf 9371729710346070769708) (lf 417819) (lf 417819)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403))) (node (node (lf 9195012228) (lf 3457359) (lf 8707908119275567382548) (lf 9195012228)) (node (lf 3825524745) (lf 8264916043329066860560) (lf 3825524745) (lf 3825524745)) (node (lf 106115624304824) (lf 9371810779537410097204) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 1130533261996294212) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898509) (lf 819734301515366416) (lf 882796790993436704) (lf 44531361898509)) (node (lf 105015240155279) (lf 1008901980485435416) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827885064449117683724) (lf 85221278220296) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017630382) (lf 8707538817509052563464) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 954862087519248516) (lf 878297595452440606) (lf 7674737337554715590692) (lf 954862087519248516)) (node (lf 6936804533563976614036) (lf 7527136358968959959068) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 1130534357884059662) (lf 16309215443) (lf 16309215443)) (node (lf 1040507) (lf 8781713103371979554824) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3506477) (lf 6493929535256949604372) (lf 4630618117)) (node (lf 35736342749201) (lf 14228414548) (lf 9076689904751377694788) (lf 35736342749201)) (node (lf 2056363) (lf 7822338316140471222316) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 1062940781927301158) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3473755) (lf 7305649325995941199894) (lf 42334217805837)) (node (lf 3154485291) (lf 864770298124697616) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1071971070926241872) (lf 7047274535) (lf 7047274535))) (node (node (lf 82209907429036952849055752) (lf 107212852920344) (lf 936849882931986464) (lf 82209907429036952849055752)) (node (lf 401455) (lf 954868679756480536) (lf 401455) (lf 401455)) (node (lf 8117504253868195217548) (lf 1130531058946473992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892977) (lf 6493992579054663139336) (lf 892977) (lf 892977))) (node (node (lf 118209782210711) (lf 10603749406) (lf 9076590809066900946982) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 117658213859356) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 85222217744406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040449) (lf 6789140486433576091660) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1107966880112705556) (lf 1543577607)) (node (lf 319523) (lf 702640708586242064) (lf 9076843028238220197958) (lf 319523)) (node (lf 864795044384964764) (lf 100067235512366) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587351) (lf 1044931880975925296) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049477) (lf 3375473) (lf 8560117995003019984918) (lf 95118293049477)) (node (lf 97318390292621) (lf 139647641436176) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661100425350) (lf 7896125303430559924288) (lf 117661100425350) (lf 117661100425350)) (node (lf 1908841) (lf 1108015261108060268) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 117660831105048) (lf 1107994367903711264) (lf 1204243)) (node (lf 106114751783057) (lf 15033171992) (lf 106114751783057) (lf 106114751783057)) (node (lf 12322920488879407022094) (lf 882790748511567884) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443662549) (lf 7674638242969750470664) (lf 16443662549) (lf 16443662549))) (node (node (lf 84626873552489231146975240) (lf 864786790463569966) (lf 7674674293757002055728) (lf 84626873552489231146975240)) (node (lf 135801968320663) (lf 8264952079822667284510) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430036119) (lf 1130534358420930582) (lf 14430036119) (lf 14430036119)) (node (lf 3547567) (lf 8781695091172493295628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 9002839851673342902292) (lf 11208417415)) (node (lf 3691372583) (lf 7084252365015470014480) (lf 3691372583) (lf 3691372583)) (node (lf 12819292335) (lf 7896161322331974303790) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1044936279022436408) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387275) (lf 3416479) (lf 8707908120375079010326) (lf 96216999387275)) (node (lf 26941189316623) (lf 86866250678296) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754491495030974873608) (lf 123158993305676) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 130307833036972) (lf 7231790284410349322248) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 46732801187861) (lf 107212853280796) (lf 8560036937906308562980) (lf 46732801187861)) (node (lf 16308920467) (lf 7822203199355556839452) (lf 16308920467) (lf 16308920467)) (node (lf 6510223437) (lf 1130494775464869902) (lf 6510223437) (lf 6510223437)) (node (lf 17114783959) (lf 8781532959386884407304) (lf 17114783959) (lf 17114783959))) (node (node (lf 85835946946058649289785356) (lf 918834384642531382) (lf 9076689893756261417008) (lf 85835946946058649289785356)) (node (lf 3825639449) (lf 918821190503039006) (lf 3825639449) (lf 3825639449)) (node (lf 778323) (lf 129752774836256) (lf 778323) (lf 778323)) (node (lf 3522833) (lf 1062927584633028622) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 7231862345302922264590) (lf 90119)) (node (lf 103914386137229) (lf 12215148598) (lf 8707908134668730171440) (lf 103914386137229)) (node (lf 12953526453) (lf 116558836432926) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 135250333057056) (lf 614427) (lf 614427))) (node (node (lf 1677795335) (lf 3375433) (lf 8781532965983954173972) (lf 1677795335)) (node (lf 1035927981531652258) (lf 9371648630159615164432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17114325151) (lf 123156980039726) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 1130534360702631992) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 3211649) (lf 792723697592205344) (lf 96217938911367)) (node (lf 61026049777679) (lf 1144001175226662936) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 123159664394326) (lf 15772262603) (lf 15772262603)) (node (lf 1040495) (lf 8781316786604770230280) (lf 1040495) (lf 1040495))) (node (node (lf 117108525670547) (lf 963877533110681628) (lf 7674638258362913259556) (lf 117108525670547)) (node (lf 64325255864341) (lf 7084360458003596869660) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556881) (lf 882790748645785614) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896681) (lf 8781541966586139164680) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1597579) (lf 3522847) (lf 8560181040999756775438) (lf 1597579)) (node (lf 999886538786652302) (lf 954875276826345539) (lf 8781541992974418231352) (lf 999886538786652302)) (node (lf 1548459) (lf 100067101294636) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1130500274633703462) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3424597) (lf 747680004065984534) (lf 9597722763)) (node (lf 7046832165) (lf 95667175669776) (lf 7046832165) (lf 7046832165)) (node (lf 581699) (lf 7822338320538517733428) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1130531063107223622) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398543) (lf 918841536031588368) (lf 1107976775717404704) (lf 44533509398543)) (node (lf 8781505959783715651750) (lf 98960878764056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 792718755695558664) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976881) (lf 792708304429383688) (lf 7449976881) (lf 7449976881))) (node (node (lf 47830836387863) (lf 819741998096760862) (lf 8707800041680603316260) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 9371810766343270563868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 747682760227078164) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 738667307118886924) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 8559964871516177481748) (lf 10000343173)) (node (lf 53328528777241) (lf 14362632278) (lf 8707908145663846449220) (lf 53328528777241)) (node (lf 4362575917) (lf 117659287601196) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 1130537658029604902) (lf 8523620447) (lf 8523620447))) (node (node (lf 86321394720907) (lf 3408225) (lf 8707610882799672016918) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 918813493921644560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 954875284410613892) (lf 1008906378532159542) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6912794663) (lf 1062977065811017832) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697059465) (lf 98960543219736) (lf 1107986671322202144) (lf 114908697059465)) (node (lf 3288702993) (lf 116553870278680) (lf 3288702993) (lf 3288702993)) (node (lf 5436432399) (lf 1130537656016338952) (lf 5436432399) (lf 5436432399)) (node (lf 663601) (lf 8707601867903835865096) (lf 663601) (lf 663601))) (node (node (lf 963870386419851398) (lf 878297596391964716) (lf 7674728331454972461094) (lf 963870386419851398)) (node (lf 135802102669491) (lf 7527046288075924013086) (lf 135802102669491) (lf 135802102669491)) (node (lf 12617996332616565440534) (lf 1130500273559961622) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3187075) (lf 8707601870102859120652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 7305658332095684329492) (lf 4764852231)) (node (lf 1351717) (lf 819734300642705424) (lf 9076843033735778336848) (lf 1351717)) (node (lf 8523358271) (lf 105564793733166) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600452128) (lf 1130534360165761072) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7527046280383705464964) (lf 3309941) (lf 8707745990788493377558) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 864776894657298456) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259987013) (lf 123158187999296) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 7305541231908302716936) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 139646432993304) (lf 1062977062656868384) (lf 10134659219)) (node (lf 864788446912544912) (lf 7084261378811794538524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 663629) (lf 1044920335097200652) (lf 663629) (lf 663629)) (node (lf 1103514964915290292) (lf 7231952413996934955016) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 237595) (lf 1144021519413788718) (lf 7305793455477668479024) (lf 237595)) (node (lf 9076653869361651826838) (lf 7527091324072197799966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 138000520839200) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 6051207674188580175886) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 8707601871202370748430) (lf 77978150488493595035746308)) (node (lf 990895282651873428) (lf 963875879145463872) (lf 8781713125362212110384) (lf 990895282651873428)) (node (lf 499755) (lf 123155906297886) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 828752501791981604) (lf 2056413) (lf 2056413))) (node (node (lf 40133852274697) (lf 3391821) (lf 8707754996888236507156) (lf 40133852274697)) (node (lf 3288653861) (lf 711647910793822224) (lf 3288653861) (lf 3288653861)) (node (lf 4362543137) (lf 7527091336166825705524) (lf 4362543137) (lf 4362543137)) (node (lf 8929278100447367282850) (lf 891820488761327684) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206245908618) (lf 734173610343907344) (lf 936838887815544864) (lf 783713206245908618)) (node (lf 91277957943850287122169870) (lf 963864884028997656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 698134917183275016) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 6051207670890045292552) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136348821) (lf 10469531676) (lf 7674674287159932289060) (lf 117110136348821)) (node (lf 101716973740181) (lf 98966515908636) (lf 101716973740181) (lf 101716973740181)) (node (lf 15034097808) (lf 936833944174329870) (lf 15034097808) (lf 15034097808)) (node (lf 16577798329) (lf 8707800026287440527368) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1089541) (lf 3260711) (lf 8707908115977032499214) (lf 1089541)) (node (lf 18144022470681) (lf 1008918473160097859) (lf 8707908139066776682552) (lf 18144022470681)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1130511269750145062) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624500363) (lf 3424599) (lf 891795194289324054) (lf 13624500363)) (node (lf 3825606665) (lf 7822230214356251344912) (lf 3825606665) (lf 3825606665)) (node (lf 1630403) (lf 116560312827956) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1130534361642156102) (lf 15906676901) (lf 15906676901))) (node (node (lf 26940249612301) (lf 10939924496) (lf 936845484885409824) (lf 26940249612301)) (node (lf 8781505959233624260750) (lf 1144013269854748696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 882790748243132424) (lf 130306155323589) (lf 130306155323589)) (node (lf 909393) (lf 936823494652723208) (lf 909393) (lf 909393))) (node (node (lf 84023517438318590189256710) (lf 86866250981406) (lf 8707908128071660404772) (lf 84023517438318590189256710)) (node (lf 65424767508519) (lf 1144000075715379228) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916693) (lf 1130512368053829652) (lf 14295916693) (lf 14295916693)) (node (lf 140204310388927) (lf 882782497342226444) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 828743699054985236) (lf 11074117765)) (node (lf 35736342700049) (lf 15033172003) (lf 9076861041537218084932) (lf 35736342700049)) (node (lf 4094009373) (lf 810743595270570030) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1130504673351368752) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093899) (lf 3539297) (lf 7674638250666331865110) (lf 112710479093899)) (node (lf 59926672416781) (lf 1143993478645612560) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839069255) (lf 7896161326730020814902) (lf 5839069255) (lf 5839069255)) (node (lf 15638257831) (lf 1099005862830047336) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559501) (lf 107214597963800) (lf 1062957271447273504) (lf 114910844559501)) (node (lf 3288702993) (lf 139646433034264) (lf 3288702993) (lf 3288702993)) (node (lf 7449747471) (lf 85221546655756) (lf 7449747471) (lf 7449747471)) (node (lf 16577880275) (lf 7674593206973476683784) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143619768329) (lf 918841537910636588) (lf 8707755006783841157158) (lf 18143619768329)) (node (lf 101717107859607) (lf 7084333437505344225310) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 891797948437413910) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260675) (lf 8781442889593360089100) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 8560081965106489327636) (lf 9597689991)) (node (lf 125906229502117) (lf 1008885487810838544) (lf 9076861061328427384936) (lf 125906229502117)) (node (lf 4228243487) (lf 963865983540854830) (lf 4228243487) (lf 4228243487)) (node (lf 942115) (lf 1130538758212337712) (lf 942115) (lf 942115))) (node (node (lf 1171471) (lf 3252619) (lf 8707754997987748134934) (lf 1171471)) (node (lf 6936768500368374268044) (lf 1008892084880637976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 1144026463994478664) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 6493893499862860808200) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 1108015258624950304) (lf 14161207443)) (node (lf 3691421747) (lf 7895918118056491204636) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 1130534357749841932) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086116386390102) (lf 8707691939896383438856) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1302683) (lf 954862087988478004) (lf 8781532981377116962864) (lf 1302683)) (node (lf 3825655861) (lf 864777994706092062) (lf 3825655861) (lf 3825655861)) (node (lf 1843415) (lf 138001863180320) (lf 1843415) (lf 1843415)) (node (lf 3162383) (lf 738668406630514702) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 7231916388498450808846) (lf 1335429)) (node (lf 18144022421519) (lf 13087801408) (lf 7674728341350577111096) (lf 18144022421519)) (node (lf 516139) (lf 783720897994670124) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 891802894427799588) (lf 2056415) (lf 2056415))) (node (node (lf 79174032212100) (lf 3359055) (lf 8707800032884510294036) (lf 79174032212100)) (node (lf 3825606695) (lf 6420241635954756255760) (lf 3825606695) (lf 3825606695)) (node (lf 106115557171377) (lf 7822284277342989189172) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181))) (node (node (lf 9346855575561) (lf 783715955024183312) (lf 1107975676205760544) (lf 9346855575561)) (node (lf 105015240155303) (lf 864786790262095896) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 1130484879457419272) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 7305586267904576503816) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087519248530) (lf 774708756708950046) (lf 7674728330355460833316) (lf 954862087519248530)) (node (lf 101716973625493) (lf 7896026204447548293148) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 1062934733740933134) (lf 14430150867) (lf 14430150867)) (node (lf 2007225) (lf 8707908112678497615880) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 9076861011850404134926) (lf 4630585349)) (node (lf 18144022437905) (lf 1144026463994478659) (lf 7674737355146901635140) (lf 18144022437905)) (node (lf 1466523) (lf 1008900880974020652) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1130517866820010022) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957921293) (lf 3359067) (lf 1071939182068498454) (lf 24740957921293)) (node (lf 10920724719606016802824) (lf 819734301850910736) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 46734412161093) (lf 139650057355316) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 1130531063778312272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 82209907356971112272592904) (lf 1144021517400522768) (lf 1107982273275625504) (lf 82209907356971112272592904)) (node (lf 3288719405) (lf 12214255640) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 936833943771676680) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315726417) (lf 1098953083653980168) (lf 7315726417) (lf 7315726417))) (node (node (lf 118208171532435) (lf 963877533244899358) (lf 6789194543922755797030) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 7896161312436369653788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14295802005) (lf 1130531059751780372) (lf 14295802005) (lf 14295802005)) (node (lf 1148555359906676926) (lf 1071933684510359564) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221798021) (lf 3473719) (lf 1044916484389994516) (lf 13221798021)) (node (lf 87045020344130017658339344) (lf 17046986878) (lf 9076734941847163109446) (lf 87045020344130017658339344)) (node (lf 12685058221) (lf 819750794525327406) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1130512369932877872) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293082253) (lf 3309923) (lf 7231952421693516349462) (lf 95118293082253)) (node (lf 90673421238059478307651596) (lf 117657408552976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 123157516910646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248256140) (lf 112155286855704) (lf 1044943972181000224) (lf 936845489248256140)) (node (lf 4362477585) (lf 1008923970718318616) (lf 4362477585) (lf 4362477585)) (node (lf 12322848423588385046542) (lf 792718755963994124) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2007157) (lf 6789194527430081380360) (lf 2007157) (lf 2007157))) (node (node (lf 31338296188949) (lf 13087637548) (lf 9076861025044543668262) (lf 31338296188949)) (node (lf 135801968418967) (lf 95668115193886) (lf 135801968418967) (lf 135801968418967)) (node (lf 14967038151) (lf 1062934734277804054) (lf 14967038151) (lf 14967038151)) (node (lf 3449251) (lf 8560226075896518934540) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 7305739396888977145876) (lf 10134610055)) (node (lf 1026919682161262724) (lf 6420169578360718196752) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575599) (lf 7822338317239982850094) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1130512370469748792) (lf 1990885) (lf 1990885))) (node (node (lf 3154370575) (lf 3449251) (lf 8707800033984021921814) (lf 3154370575)) (node (lf 8707709974640019669132) (lf 783713199668314136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 17046683720) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833233612) (lf 6051198663690790535176) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 29139004497941) (lf 878300893853155356) (lf 6789149506826970382372) (lf 29139004497941)) (node (lf 16308936883) (lf 8264916049926136627228) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 137998239006734) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 7674728314962298044424) (lf 17114783987) (lf 17114783987))) (node (node (lf 18143888187405) (lf 12080144436) (lf 8707755012281399296048) (lf 18143888187405)) (node (lf 3825655833) (lf 8265006123018195828766) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 138002668584992) (lf 761939) (lf 761939)) (node (lf 3440913) (lf 891790796242812942) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 8781478919489890746382) (lf 1335431)) (node (lf 86441664369572614550798350) (lf 1335368) (lf 9076680890955053170744) (lf 86441664369572614550798350)) (node (lf 1007667) (lf 7822230229749414133804) (lf 1007667) (lf 1007667)) (node (lf 1728667) (lf 1062939682415673380) (lf 1728667) (lf 1728667))) (node (node (lf 9664798854) (lf 3490127) (lf 8781695095570539806740) (lf 9664798854)) (node (lf 7046897703) (lf 94567664025616) (lf 7046897703) (lf 7046897703)) (node (lf 106115624304816) (lf 954862082686779444) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564517) (lf 1071964473856475204) (lf 7852564517) (lf 7852564517))) (node (node (lf 18143082831881) (lf 878307490117713936) (lf 936839987327189024) (lf 18143082831881)) (node (lf 131403519221903) (lf 11677319192) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 137997836353544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 8781325793804024987656) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 810737553727979550) (lf 8560181053094384680996) (lf 1237015)) (node (lf 9002857885867424759972) (lf 7822284264148849655836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1130538755930636302) (lf 14430134419) (lf 14430134419)) (node (lf 1007731) (lf 9076861008551869251592) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483200005) (lf 3522861) (lf 6789077440436839301140) (lf 2483200005)) (node (lf 53328528793617) (lf 14227767363) (lf 8560226106682844512324) (lf 53328528793617)) (node (lf 2056347) (lf 112161729380396) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1130533259983028262) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 7674584207470803320854) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 7822284257551779889168) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 105565330604086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 1130534362313244752) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724190736521) (lf 86865915133976) (lf 1044936275599491104) (lf 79724190736521)) (node (lf 35737416622097) (lf 963875879145439256) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707800064226900869260) (lf 1062934733338279944) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315529777) (lf 6789140484234552836104) (lf 7315529777) (lf 7315529777))) (node (node (lf 819742003734659206) (lf 13087522846) (lf 7231952430489609371686) (lf 819742003734659206)) (node (lf 93696104730989123407757334) (lf 123155772080156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 137998775877654) (lf 1761367) (lf 1761367)) (node (lf 8523620417) (lf 7231862344203410636812) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 6493992585651732906004) (lf 2617319431)) (node (lf 1351843) (lf 711647907975200784) (lf 8781713137456840015942) (lf 1351843)) (node (lf 1564735) (lf 9371765740242601426990) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1130531061630828592) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093893) (lf 3482023) (lf 8781478923887937257494) (lf 112710479093893)) (node (lf 130304007577771) (lf 711654505045000216) (lf 130304007577771) (lf 130304007577771)) (node (lf 126457193447558) (lf 112163071557696) (lf 126457193447558) (lf 126457193447558)) (node (lf 860233) (lf 1130538762238869612) (lf 860233) (lf 860233))) (node (node (lf 1543675923) (lf 123156241842200) (lf 1044949469739221024) (lf 1543675923)) (node (lf 106114751766673) (lf 1144037459110920216) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322920488879004368910) (lf 891797947766325260) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662517) (lf 8560081958509419560968) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330320810210796666888) (lf 95668450951214) (lf 8560118009296671146032) (lf 10330320810210796666888)) (node (lf 7010591510958326464662) (lf 98966650126366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577650839) (lf 90170355646496) (lf 16577650839) (lf 16577650839)) (node (lf 3178761) (lf 8781713105571002810380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 7305793440084505690132) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 702640711539064848) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 116559910174766) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 1130531062167699512) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365063) (lf 3383707) (lf 8781695096670051434518) (lf 87420906365063)) (node (lf 61026184060967) (lf 918821190502694936) (lf 61026184060967) (lf 61026184060967)) (node (lf 12101532526851584983048) (lf 139651667968076) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1067481769849749676) (lf 7305577260705321746440) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840616371656237074) (lf 918820090991370268) (lf 8707610890496253411364) (lf 83418980840616371656237074)) (node (lf 8929043885775664726162) (lf 7895990175650529263644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 792718756098211854) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783927) (lf 9076680864566774104072) (lf 17114783927) (lf 17114783927))) (node (node (lf 85837127537679366701088780) (lf 954863187500105782) (lf 8560226095687728234544) (lf 85837127537679366701088780)) (node (lf 4362543129) (lf 963857187447832606) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 138004547862560) (lf 778315) (lf 778315)) (node (lf 3391763) (lf 1071934784021987342) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 155659) (lf 3375385) (lf 7305649321597894688782) (lf 155659)) (node (lf 121506572181645) (lf 12214362166) (lf 8781695110963702595632) (lf 121506572181645)) (node (lf 105565532897460) (lf 8265105202209998159902) (lf 105565532897460) (lf 105565532897460)) (node (lf 104576584825608356753915930) (lf 138005219033120) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1677795333) (lf 3408201) (lf 9076680871163843870740) (lf 1677795333)) (node (lf 1035923583015338118) (lf 6420178585559972954128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1581121) (lf 9371954891426951331886) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1130537659237564472) (lf 1925283) (lf 1925283))) (node (node (lf 6420178585566483398790) (lf 79169333690384) (lf 828752495148040224) (lf 6420178585566483398790)) (node (lf 91276186993368266130636814) (lf 864785690750451736) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 9371954913417183887446) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 9002677715489687502856) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136283283) (lf 1008895937198424092) (lf 8560081973902582349860) (lf 117110136283283)) (node (lf 64324987297813) (lf 810733699665920028) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097868) (lf 1130511268139532302) (lf 15034097868) (lf 15034097868)) (node (lf 2023669) (lf 9002902895471056437256) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335443) (lf 3277089) (lf 8707754993589701623822) (lf 1335443)) (node (lf 999903581552459926) (lf 954875284275494988) (lf 8560226100085774745656) (lf 999903581552459926)) (node (lf 1548443) (lf 7527136367765052981292) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 828753601303609382) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624254603) (lf 3473749) (lf 792716001010778134) (lf 13624254603)) (node (lf 3825508361) (lf 9371729694952907980816) (lf 3825508361) (lf 3825508361)) (node (lf 614467) (lf 8265060178308352278580) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1062958374113345606) (lf 15638241445) (lf 15638241445))) (node (node (lf 18143082815497) (lf 963849490866397200) (lf 828759092217905184) (lf 18143082815497)) (node (lf 8781442908838841073806) (lf 963869282075574296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871749) (lf 1130500272620437512) (lf 130305886871749) (lf 130305886871749)) (node (lf 909417) (lf 828737101985218568) (lf 909417) (lf 909417))) (node (node (lf 47832447000599) (lf 878301993499017246) (lf 8781587017975575740452) (lf 47832447000599)) (node (lf 1499191) (lf 918820090991411228) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 792718756500865044) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2089087) (lf 747674506507845644) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3506479) (lf 8707538824106122330132) (lf 11074084997)) (node (lf 35736342732817) (lf 14362001475) (lf 8781695121958818873412) (lf 35736342732817)) (node (lf 4362575901) (lf 123156845821996) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 1107976778201088038) (lf 6510338079) (lf 6510338079))) (node (node (lf 95117487743115) (lf 3440993) (lf 6789194535126662774806) (lf 95117487743115)) (node (lf 1417261) (lf 963849490866438160) (lf 1417261) (lf 1417261)) (node (lf 1026932878448541828) (lf 12214403126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040927463) (lf 1130533264412213352) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559503) (lf 107214463729688) (lf 891820483057057824) (lf 114910844559503)) (node (lf 401453) (lf 117653516124184) (lf 401453) (lf 401453)) (node (lf 7449747527) (lf 1130538755527983112) (lf 7449747527) (lf 7449747527)) (node (lf 13577299093589848621104) (lf 6494001586253917896712) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 18143619768341) (lf 878301994438541356) (lf 8560172046994641551398) (lf 18143619768341)) (node (lf 105015777091751) (lf 8264916051025648255006) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248672278) (lf 828747553654112278) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 6789194529629104635916) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 6789194534027151147028) (lf 2617434119)) (node (lf 3557138469) (lf 864770297587499024) (lf 8781713142954398154832) (lf 3557138469)) (node (lf 4228309039) (lf 9371810776238875213870) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 1098975076504469552) (lf 15101321425) (lf 15101321425))) (node (node (lf 7527046286980976582794) (lf 3342709) (lf 8781532967083465801750) (lf 7527046286980976582794)) (node (lf 130304812916909) (lf 85766739034136) (lf 130304812916909) (lf 130304812916909)) (node (lf 40136939708425) (lf 139650862661696) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 8707493781512778776584) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 734173611149213724) (lf 1071984262045827104) (lf 12013707411)) (node (lf 105564995960976) (lf 711654507863588892) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436448785) (lf 1130531059214909452) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 7305739390291907379208) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 819754099167117364) (lf 7674728336952530599984) (lf 253979)) (node (lf 9076653868811560468630) (lf 8264961087021922041886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 101165472088096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 6124994650483552600078) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 8781388847497343172622) (lf 1106053)) (node (lf 990895282651873420) (lf 1008911876090257472) (lf 9003074054247129382960) (lf 990895282651873420)) (node (lf 499739) (lf 9371954882630858309662) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 882795697320525860) (lf 1810587) (lf 1810587))) (node (node (lf 4899086345) (lf 3440973) (lf 8781541973183208931348) (lf 4899086345)) (node (lf 3825524773) (lf 8264852992934283558928) (lf 3825524773) (lf 3825524773)) (node (lf 4362477601) (lf 8264961099116549947444) (lf 4362477601) (lf 4362477601)) (node (lf 1876069) (lf 1130512371275055172) (lf 1876069) (lf 1876069))) (node (node (lf 783713206245908614) (lf 711647910458277904) (lf 1044925280483049504) (lf 783713206245908614)) (node (lf 91277957943850287122137102) (lf 1008900880973791256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928820162629) (lf 698136016694919176) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 6493929528659879837704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 13087506460) (lf 8560118002699601379364) (lf 117110136283269)) (node (lf 99517816152213) (lf 7084369465202851627036) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 1130517865209397262) (lf 1728595) (lf 1728595)) (node (lf 2023609) (lf 8781587002582412951560) (lf 2023609) (lf 2023609)))) (node (node (node (lf 872488965) (lf 3326247) (lf 8781695092272004923406) (lf 872488965)) (node (lf 18144022470673) (lf 13691543628) (lf 8781695115361749106744) (lf 18144022470673)) (node (lf 1564827) (lf 105564659515436) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 891803996086911014) (lf 6241820701) (lf 6241820701))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 936831191234117654) (lf 7453250302387237781643)) (node (lf 7046897713) (lf 8264952072126085890064) (lf 7046897713) (lf 7046897713)) (node (lf 1663171) (lf 8265105214304626065460) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1130537660177088582) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398541) (lf 9664225296) (lf 1044931877552914464) (lf 44533509398541)) (node (lf 1450033) (lf 864791188308672536) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 1130511267736879112) (lf 114912724033677) (lf 114912724033677)) (node (lf 909361) (lf 1044909887320227848) (lf 909361) (lf 909361))) (node (node (lf 84023517546404981246148614) (lf 918821190502998046) (lf 8781695104366632828964) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 7822338307344378200092) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 936833944576983060) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555360443678942) (lf 936825693675978764) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 882786895388737556) (lf 13221601413)) (node (lf 53328528744465) (lf 15033720928) (lf 8560226107782356140102) (lf 53328528744465)) (node (lf 12953559221) (lf 8264952088618760306734) (lf 12953559221) (lf 12953559221)) (node (lf 1040479) (lf 882802294390292528) (lf 1040479) (lf 1040479))) (node (node (lf 86321394720901) (lf 3162467) (lf 8560081966206000955414) (lf 86321394720901)) (node (lf 59926403915789) (lf 8265060158517142978576) (lf 59926403915789) (lf 59926403915789)) (node (lf 47833655336967) (lf 116560447045686) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577847527) (lf 1130537662458789992) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559497) (lf 107215269134360) (lf 1071964470836232224) (lf 114910844559497)) (node (lf 4362477585) (lf 13690830872) (lf 4362477585) (lf 4362477585)) (node (lf 5033746447) (lf 738675560435449868) (lf 5033746447) (lf 5033746447)) (node (lf 16577880243) (lf 8560036922513145774088) (lf 16577880243) (lf 16577880243))) (node (node (lf 31338296188951) (lf 1008900885470511148) (lf 8560226090190170095654) (lf 31338296188951)) (node (lf 135802102669479) (lf 783713201413275678) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 1130512368188047382) (lf 14430134471) (lf 14430134471)) (node (lf 3293443) (lf 8707691942095406694412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 8707655917696434176020) (lf 10134560903)) (node (lf 810742502000967812) (lf 9663873040) (lf 9076870070726705397868) (lf 810742502000967812)) (node (lf 8523341871) (lf 1008901980485648430) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 882806692436803640) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603766799) (lf 3277175) (lf 8781541974282720559126) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 10469212184) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 14227767368) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8559928836122088685576) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 1108016358136594464) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 8264852999531353325596) (lf 3557187603) (lf 3557187603)) (node (lf 794705) (lf 698140415144149006) (lf 794705) (lf 794705)) (node (lf 13798732086116386390070) (lf 8781478916191355863048) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1269907) (lf 963869287243235380) (lf 9076680886557006659632) (lf 1269907)) (node (lf 31339772813337) (lf 7527136360068471586846) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843413) (lf 108862053597216) (lf 1843413) (lf 1843413)) (node (lf 3244303) (lf 792711602964267022) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 7305703364793423233038) (lf 1597573)) (node (lf 86440483642843358226989070) (lf 112163272884296) (lf 8560172056890246201400) (lf 86440483642843358226989070)) (node (lf 1007679) (lf 8264925065921484406828) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971))) (node (node (lf 79174032212100) (lf 3408207) (lf 8781587009179482718228) (lf 79174032212100)) (node (lf 3288653833) (lf 7084324422609508073488) (lf 3288653833) (lf 3288653833)) (node (lf 869299194305118384) (lf 8265006135112823734324) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852630117) (lf 1130531062973005892) (lf 7852630117) (lf 7852630117))) (node (node (lf 18143082831885) (lf 783705504496336912) (lf 792724797103849504) (lf 18143082831885)) (node (lf 97318524477583) (lf 95662343831576) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 698140414741495816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 7674521149379438624776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954862087049461892) (lf 878296495940796446) (lf 8560172045895129923620) (lf 954862087049461892)) (node (lf 134702591025317) (lf 100066027552796) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 1130533258372415502) (lf 16309199059) (lf 16309199059)) (node (lf 1908921) (lf 8781695088973470040072) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1409392645) (lf 3440941) (lf 675621310113693716) (lf 1409392645)) (node (lf 35736342749209) (lf 1144026468625399884) (lf 8707755023276515573828) (lf 35736342749209)) (node (lf 2056371) (lf 11543314476) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 1044926383417786406) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143965709) (lf 3391835) (lf 1107967979624333334) (lf 42333143965709)) (node (lf 10920940896786848186376) (lf 8264961079325340647440) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 55531042086981) (lf 864791188845625398) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1062963871671484496) (lf 1892455) (lf 1892455))) (node (node (lf 82209907429036952849072140) (lf 89620666875928) (lf 882806686598234144) (lf 82209907429036952849072140)) (node (lf 4362477615) (lf 1144014369366392856) (lf 4362477615) (lf 4362477615)) (node (lf 130305886822541) (lf 1130517864806744072) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726385) (lf 1107960283042938888) (lf 7315726385) (lf 7315726385))) (node (node (lf 100615985488007) (lf 1008895937332641822) (lf 7674638259462424887334) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 116558702215196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416725) (lf 1062934734143586324) (lf 16443416725) (lf 16443416725)) (node (lf 9408965512754617893054) (lf 1107962482066194444) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3506487) (lf 1062930883167911956) (lf 1105927)) (node (lf 87046201075363972785569808) (lf 17046683715) (lf 8707908146763358076998) (lf 87046201075363972785569808)) (node (lf 12685058205) (lf 7896026214343152943150) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 936845489918836784) (lf 17114603743) (lf 17114603743))) (node (node (lf 112710479126669) (lf 3342691) (lf 7305739397988488773654) (lf 112710479126669)) (node (lf 90673421238059478307602444) (lf 123154966773776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023044231) (lf 139650191573046) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248256136) (lf 112163272884248) (lf 1062958370958917664) (lf 936845489248256136)) (node (lf 106114751783085) (lf 14362001432) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920481182422974478) (lf 1130500272888872972) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1675403390463279188) (lf 7231916385199915925512) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 31337759285257) (lf 810743601377476654) (lf 7231952435987167510576) (lf 31337759285257)) (node (lf 105015642742935) (lf 9371729702649489375262) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 1130533258909286422) (lf 14967038103) (lf 14967038103)) (node (lf 3482023) (lf 8707800028486463782924) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 7674674278363839266836) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 6641530507245635469328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 112161863598126) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 936849887965347896) (lf 1876163) (lf 1876163))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 8781587010278994346006) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 810734797835190296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12101532530700077023300) (lf 116561923440716) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 130307833233580) (lf 6493920521460625080328) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46731190542357) (lf 878301993364799516) (lf 7305658340891777351716) (lf 46731190542357)) (node (lf 12282388627) (lf 94568469331996) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 738675560569667598) (lf 5436448841) (lf 5436448841)) (node (lf 16577880247) (lf 8560172030501967134728) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 1144013272338382900) (lf 8781541988576371720240) (lf 33537050976269)) (node (lf 4362543157) (lf 105563719991326) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 127553751547936) (lf 761931) (lf 761931)) (node (lf 3457297) (lf 936826793187606542) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 8560172033800502018062) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 589891) (lf 7674737348549831868472) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 8264952087519248678956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056395) (lf 1071946881670430756) (lf 2056395) (lf 2056395))) (node (node (lf 9664798852) (lf 3539279) (lf 9076843000750429503508) (lf 9664798852)) (node (lf 7046750217) (lf 7084333429808762830864) (lf 7046750217) (lf 7046750217)) (node (lf 106115624272048) (lf 963869282075738164) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778560549) (lf 1130534361507938372) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854089) (lf 89619861930000) (lf 1044926379994693664) (lf 26939175854089)) (node (lf 131403384971407) (lf 1144009971319816216) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 738675560167014408) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976937) (lf 9076473698983914684424) (lf 7449976937) (lf 7449976937))) (node (node (lf 17044108140563) (lf 810734798842003486) (lf 8707755005684329529380) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 7896071240443822080028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 698140415546802196) (lf 16309182611) (lf 16309182611)) (node (lf 1007723) (lf 639588115048153100) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 7231799298206673846292) (lf 4630683653)) (node (lf 53330676293663) (lf 14228676692) (lf 8707800059272789360708) (lf 53330676293663)) (node (lf 9224227824150015983770) (lf 116559775957036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 1071947981182058534) (lf 1826911) (lf 1826911))) (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 8707601875600417259542) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 8265006115321614434320) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 9371810780636921724982) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 1098992668690514000) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316511015053) (lf 107212987154456) (lf 1062950674377408544) (lf 97316511015053)) (node (lf 4362477615) (lf 1008911876090232856) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 1130533257969762312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 860241) (lf 7305649318299359805448) (lf 860241) (lf 860241))) (node (node (lf 963857191810515078) (lf 1144001175226966046) (lf 7674674288259443916838) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 9371954881531346681884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003847) (lf 738675561106538518) (lf 65426781003847) (lf 65426781003847)) (node (lf 794689) (lf 7305649320498383061004) (lf 794689) (lf 794689)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 6789140490831622602772) (lf 4764803079)) (node (lf 1368227) (lf 774698303697911824) (lf 9076861042636729712710) (lf 1368227)) (node (lf 4362592311) (lf 7527136368864564609070) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 1062946279485440048) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552966797) (lf 3178869) (lf 7305793441184017317910) (lf 112711552966797)) (node (lf 103915728511141) (lf 774704900767711256) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575395639430) (lf 7896161332227578953792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638249700) (lf 5460866824533992112136) (lf 15638249700) (lf 15638249700))) (node (node (lf 3422724115) (lf 1335320) (lf 1062963868517138464) (lf 3422724115)) (node (lf 864788446912544912) (lf 17046683672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 1130512367516958732) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 8707655911099364409352) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330428900450345598996) (lf 954870335063883822) (lf 8707691961886615994416) (lf 10330428900450345598996)) (node (lf 9076653869361651925158) (lf 9371756724247253647390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 91269867290656) (lf 135804116164807) (lf 135804116164807)) (node (lf 3211529) (lf 9076861010750892507148) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 7674728321559367811092) (lf 13356032135)) (node (lf 100617059360903) (lf 7822122127965194256400) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325175) (lf 9371900848231422787630) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1062950677531951160) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387271) (lf 3441023) (lf 9076843001849941131286) (lf 96216999387271)) (node (lf 61026184060943) (lf 963857187447488536) (lf 61026184060943) (lf 61026184060943)) (node (lf 12101532530700077006856) (lf 117661971955796) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 130307430383788) (lf 7674512142180183867400) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 83418980840614172431630340) (lf 918841536836894748) (lf 6789194542823244169252) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 8264925057125391384604) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 1130500273023090702) (lf 5436448785) (lf 5436448785)) (node (lf 16577781943) (lf 7674737322161552801800) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280084) (lf 954870335600754742) (lf 8707800048277673082928) (lf 85837127663781805736280084)) (node (lf 106115288719541) (lf 10603790366) (lf 106115288719541) (lf 106115288719541)) (node (lf 778267) (lf 130852286480416) (lf 778267) (lf 778267)) (node (lf 3277077) (lf 1107963581577822222) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548875) (lf 3408153) (lf 7674584203072756809742) (lf 548875)) (node (lf 846763051944411276) (lf 1144014369366499382) (lf 9003056039848619868208) (lf 846763051944411276)) (node (lf 516157) (lf 117658348077086) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037))) (node (node (lf 4899020805) (lf 3457353) (lf 7674737328758622568468) (lf 4899020805)) (node (lf 1035927981061849222) (lf 6715326490739862650896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35737953509409) (lf 139649654702126) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990851) (lf 1107986673805738040) (lf 1990851) (lf 1990851))) (node (node (lf 711647915559436422) (lf 107212047581200) (lf 882795691481792544) (lf 711647915559436422)) (node (lf 91277957943850287122169894) (lf 94562832187416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 139652339056726) (lf 15772246155) (lf 15772246155)) (node (lf 909359) (lf 9076464691784659927048) (lf 909359) (lf 909359))) (node (node (lf 99516339626117) (lf 1008892084880957468) (lf 8707655926492527198244) (lf 99516339626117)) (node (lf 93089501971846011145191444) (lf 7896017197248293535772) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027423888) (lf 891797947900542990) (lf 14027423888) (lf 14027423888)) (node (lf 16577896633) (lf 9076689871766028861448) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1597587) (lf 3309861) (lf 8707800029585975410702) (lf 1597587)) (node (lf 999903581552459918) (lf 963882476215304259) (lf 8707800052675719594040) (lf 999903581552459918)) (node (lf 2056381) (lf 7822284272944942678060) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1130504672680280102) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3359063) (lf 828744798566613014) (lf 11476787339)) (node (lf 7046897701) (lf 7084360451406527102992) (lf 7046897701) (lf 7046897701)) (node (lf 680003) (lf 112162266251316) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1130533262130511942) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 963877532305375248) (lf 882802288551657504) (lf 26939175837705)) (node (lf 8781505959783715651726) (lf 1008905279020367896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 828747552714588168) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944145) (lf 882780298318970888) (lf 7449944145) (lf 7449944145))) (node (node (lf 47832447049751) (lf 864777994370547742) (lf 9002947946860493013028) (lf 47832447049751)) (node (lf 31339772796967) (lf 954848888547246108) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200348022960848916) (lf 828747553519894548) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523800687) (lf 792710503452639244) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 13221568645) (lf 3522863) (lf 8781325800401094754324) (lf 13221568645)) (node (lf 53328528777233) (lf 14362894422) (lf 9076843027138708570180) (lf 53328528777233)) (node (lf 4094074925) (lf 9371954890327439704108) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 1130538757541249062) (lf 778327) (lf 778327))) (node (node (lf 112709673787531) (lf 3473761) (lf 7231916392896497319958) (lf 112709673787531)) (node (lf 26941055082509) (lf 1008885487811231760) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276495052932) (lf 7896125297933001785398) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 1071984265065775208) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 100066497314840) (lf 936856480001851424) (lf 97316510998665)) (node (lf 35737416605713) (lf 123151745351704) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436399631) (lf 698136016963354636) (lf 5436399631) (lf 5436399631)) (node (lf 7986913395) (lf 6789149491433807593480) (lf 7986913395) (lf 7986913395))) (node (node (lf 13745439023113) (lf 864785697394393132) (lf 8707745999584586399782) (lf 13745439023113)) (node (lf 105015777091735) (lf 94568603549726) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419007622332438) (lf 882790749182656534) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3219847) (lf 7305703363693911605260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 7231916391796985692180) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 79169669234704) (lf 9076861048134287851600) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 918829986596061230) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 1130537658700693552) (lf 15101305041) (lf 15101305041))) (node (node (lf 7527046286980775231620) (lf 3162487) (lf 7674737329858134196246) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 954848888546885656) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874311) (lf 1008918473160097864) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 5460875831733246869512) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 711654507528044572) (lf 1108013059601661984) (lf 14161191059)) (node (lf 105564995944592) (lf 7526983236581629083676) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223433) (lf 1062934733606715404) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260759) (lf 7674674271766769500168) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 221203) (lf 878301994975412276) (lf 8560172052492199690288) (lf 221203)) (node (lf 1515577) (lf 100066161770526) (lf 1515577) (lf 1515577)) (node (lf 15101255893) (lf 138001057775648) (lf 15101255893) (lf 15101255893)) (node (lf 3260685) (lf 7305586271203111387150) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 7674593210272011567118) (lf 1138821)) (node (lf 8117414155484147122316) (lf 12886237248) (lf 9076861030542101807152) (lf 8117414155484147122316)) (node (lf 1007677) (lf 139648580960286) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 891802890870751259) (lf 1827027) (lf 1827027))) (node (node (lf 4899151881) (lf 3457357) (lf 9076689878363098628116) (lf 4899151881)) (node (lf 2617548809) (lf 86871082516496) (lf 2617548809) (lf 2617548809)) (node (lf 96716463925156082222497824) (lf 100067638165556) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315726437) (lf 936856485035114564) (lf 7315726437) (lf 7315726437))) (node (node (lf 783713206178758790) (lf 878288798419763216) (lf 1062939679260966944) (lf 783713206178758790)) (node (lf 97318524510375) (lf 11543085080) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 1130481580922486792) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 6789077433839769534472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733704834072708) (lf 1144000075715338268) (lf 8707691955289546227748) (lf 810733704834072708)) (node (lf 103916265447589) (lf 7527091322972686172188) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 1044920335231418382) (lf 5839167571) (lf 5839167571)) (node (lf 2007273) (lf 9002947931467330224136) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1409359877) (lf 3375401) (lf 9076842997451894620174) (lf 1409359877)) (node (lf 35736342749213) (lf 13690830915) (lf 8781713129760258621496) (lf 35736342749213)) (node (lf 2056383) (lf 918828887084433452) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 1130512369261789222) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3490135) (lf 1044917583901622294) (lf 1155085)) (node (lf 7046832137) (lf 98965710602256) (lf 7046832137) (lf 7046832137)) (node (lf 1728707) (lf 117659824472116) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1130538759688732742) (lf 16443547813) (lf 16443547813))) (node (node (lf 26940249612297) (lf 13087408144) (lf 1062946276330831904) (lf 26940249612297)) (node (lf 3288719405) (lf 100060390408216) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 891797947497889800) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 1062924286098145288) (lf 7449747505) (lf 7449747505))) (node (node (lf 84023517546408279848181766) (lf 918841536971112478) (lf 8781713118765142343716) (lf 84023517546408279848181766)) (node (lf 30239992635415) (lf 8265060165114212745244) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803989) (lf 1130517865612050452) (lf 14832803989) (lf 14832803989)) (node (lf 1148555360443678910) (lf 1044912086343483404) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 891794094777696276) (lf 11074183301)) (node (lf 53330676293657) (lf 15033172035) (lf 8707800060372300988486) (lf 53330676293657)) (node (lf 12953559213) (lf 98967723868206) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 1130511270421233712) (lf 778271) (lf 778271))) (node (node (lf 95117487743109) (lf 3195235) (lf 8781442895090918227990) (lf 95117487743109)) (node (lf 90673421238059478307651620) (lf 112159850332176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6912925767) (lf 8265105215404137693238) (lf 6912925767) (lf 6912925767)) (node (lf 16040911047) (lf 1108013062084804712) (lf 16040911047) (lf 16040911047))) (node (node (lf 792713258540826760) (lf 13086818328) (lf 1107993268392067104) (lf 792713258540826760)) (node (lf 532529) (lf 14227767320) (lf 532529) (lf 532529)) (node (lf 7449665551) (lf 747682759690207244) (lf 7449665551) (lf 7449665551)) (node (lf 16309182643) (lf 8707610875103090622472) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301641) (lf 11544059948) (lf 8707908129171172032550) (lf 31337759301641)) (node (lf 135802102669463) (lf 7895990176750040891422) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650899) (lf 1044920335768289302) (lf 16577650899) (lf 16577650899)) (node (lf 3318163) (lf 8707745985290935238668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 8781442893991406600212) (lf 11208302727)) (node (lf 1026919682631049378) (lf 1143993478645219344) (lf 9076897092324469669996) (lf 1026919682631049378)) (node (lf 8523341855) (lf 11677532206) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 1130511270958104632) (lf 1892581) (lf 1892581))) (node (node (lf 2080514063) (lf 3309943) (lf 9076689879462610255894) (lf 2080514063)) (node (lf 8707655931444491223180) (lf 1144000075715018776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120437257) (lf 14362001480) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 5534689829625983565832) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 878297595318222876) (lf 1108019656671526944) (lf 1220629)) (node (lf 12282405043) (lf 86871887822876) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 1130485979371716622) (lf 6510223377) (lf 6510223377)) (node (lf 13798700558169410289718) (lf 9002839845076273135624) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269899) (lf 1008905283517022260) (lf 7674737344151785357360) (lf 1269899)) (node (lf 4362543159) (lf 7822284265248361283614) (lf 4362543159) (lf 4362543159)) (node (lf 15034138836) (lf 138001997414432) (lf 15034138836) (lf 15034138836)) (node (lf 3375377) (lf 828740400520101902) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 8560081961807954444302) (lf 1138823)) (node (lf 86441664234464075638292494) (lf 116561319460936) (lf 8707746009480191049784) (lf 86441664234464075638292494)) (node (lf 417835) (lf 95669054717996) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 936838892849070116) (lf 1728715) (lf 1728715))) (node (node (lf 79174032212100) (lf 3440975) (lf 9076734914359372414996) (lf 79174032212100)) (node (lf 7046832167) (lf 774698305577123856) (lf 7046832167) (lf 7046832167)) (node (lf 869299194305118384) (lf 105565196386356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 1062957274601717828) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854093) (lf 878297594512916496) (lf 828753594659684384) (lf 26939175854093)) (node (lf 131403519221927) (lf 963865983540641816) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344237589254090412032012) (lf 1130485978969063432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017663150) (lf 8559964864919107715080) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7822230220957683957892) (lf 783715955963707422) (lf 8707745998485074772004) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 864776895194464284) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 1071941932995690510) (lf 14295916691) (lf 14295916691)) (node (lf 135256306679992) (lf 9076842994153359736840) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 6124994653782087483412) (lf 2483134469)) (node (lf 53328528793625) (lf 963886879429279828) (lf 8781541999571487998020) (lf 53328528793625)) (node (lf 1400987) (lf 1144008871808401452) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1130531060959739942) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217707533) (lf 3440987) (lf 6493992586751244533782) (lf 42334217707533)) (node (lf 1400875) (lf 100065222246416) (lf 1400875) (lf 1400875)) (node (lf 46734412128261) (lf 7896071254737473241142) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 1130533262801600592) (lf 7047274567) (lf 7047274567))) (node (node (lf 82209907429036952849072136) (lf 85766403489816) (lf 891813885987192864) (lf 82209907429036952849072136)) (node (lf 3288719377) (lf 105557948629016) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 1044920334828765192) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893009) (lf 6125057697579801018376) (lf 893009) (lf 893009))) (node (node (lf 118208171532423) (lf 10940039198) (lf 8560081975002093977638) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 9371900838335818137628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1130534358286712852) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040481) (lf 6493992581253686394892) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1071938082556870676) (lf 1006706695)) (node (lf 303139) (lf 17047249022) (lf 8781695123058330501190) (lf 303139)) (node (lf 12684992669) (lf 8264961095818015064110) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1130517867491098672) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552868493) (lf 3285391) (lf 7674674279463350894614) (lf 112711552868493)) (node (lf 97318390292645) (lf 9371954874934276915216) (lf 97318390292645) (lf 97318390292645)) (node (lf 126458200121538) (lf 12885491776) (lf 126458200121538) (lf 126458200121538)) (node (lf 15503777959) (lf 1099008061853302892) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845489248239752) (lf 116561319460888) (lf 1071965570347876384) (lf 936845489248239752)) (node (lf 97318524526737) (lf 1144031961552699416) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322920488879407054862) (lf 828747552983023628) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 13724904574675183108148) (lf 7305703361494888349704) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31338296188937) (lf 864786796906020910) (lf 7305739412282139934768) (lf 31338296188937)) (node (lf 135802505322647) (lf 6715425577628246376478) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577650887) (lf 1071941933532561430) (lf 16577650887) (lf 16577650887)) (node (lf 3514795) (lf 8707908114877520871436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 8707691946493453205524) (lf 13355835527)) (node (lf 1368103) (lf 6715317483540607893520) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 9371864819434403758126) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 1130517868027969592) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365067) (lf 3219847) (lf 9076734915458884042774) (lf 87420906365067)) (node (lf 1433647) (lf 864777994168942616) (lf 1433647) (lf 1433647)) (node (lf 12101424440460528091144) (lf 117661435084876) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1067481769849749676) (lf 6789068426640514777096) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801155093) (lf 878307490923020316) (lf 7674593222366639472676) (lf 46732801155093)) (node (lf 16308953267) (lf 7084333436405832597532) (lf 16308953267) (lf 16308953267)) (node (lf 44535388905489) (lf 747682759824424974) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783975) (lf 8707745983091911983112) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129237020685) (lf 864791188510081078) (lf 9002902917461288992816) (lf 51129237020685)) (node (lf 35737953542169) (lf 9371810767442782191646) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007709) (lf 138004279394336) (lf 1007709) (lf 1007709)) (node (lf 3490065) (lf 1044913185855111182) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 8707745986390446866446) (lf 1204363)) (node (lf 105014031999119) (lf 1597512) (lf 8560181064089500958776) (lf 105014031999119)) (node (lf 1564861) (lf 98967589650476) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1107975678689460260) (lf 1663131) (lf 1663131))) (node (node (lf 1006739467) (lf 3375445) (lf 9076861015148939018260) (lf 1006739467)) (node (lf 3825606693) (lf 783705504831881232) (lf 3825606693) (lf 3825606693)) (node (lf 106115490054320) (lf 1008905279020531764) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906709733) (lf 1130517868967493702) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898505) (lf 79169669586960) (lf 1062940778772611104) (lf 44531361898505)) (node (lf 131403384938639) (lf 819754091852234776) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 747682759421771784) (lf 114912724082885) (lf 114912724082885)) (node (lf 909421) (lf 738665108095631368) (lf 909421) (lf 909421))) (node (node (lf 47830433718291) (lf 878300893987373086) (lf 8781541981979301953572) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 8265006121918684200988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 85222083526676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089211) (lf 6051171644292049518604) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 7305586274501646270484) (lf 4630814725)) (node (lf 18143888220177) (lf 1144030864524427348) (lf 8781587035567761784900) (lf 18143888220177)) (node (lf 1548349) (lf 9371900847131911159852) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1130534359494672422) (lf 6510338135) (lf 6510338135))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 6494001593950499291158) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 105562780467216) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 918834384642572342) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798663) (lf 1130537660848177232) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697059469) (lf 94568939094040) (lf 1071957873766367264) (lf 114908697059469)) (node (lf 3288719377) (lf 12885426200) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 1071941932593037320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 860209) (lf 7674584199774221926408) (lf 860209) (lf 860209))) (node (node (lf 963870386419851410) (lf 1144021518340046878) (lf 8560118003799113007142) (lf 963870386419851410)) (node (lf 101717107957927) (lf 139648446742556) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 747682760361295894) (lf 65426780905495) (lf 65426780905495)) (node (lf 211114689036352) (lf 7674584201973245181964) (lf 211114689036352) (lf 211114689036352)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 7305649324896429572116) (lf 1543626759)) (node (lf 1400995) (lf 783705503086870544) (lf 8707908152260916215888) (lf 1400995)) (node (lf 4362592303) (lf 7822284274044454305838) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130533260654116912) (lf 1843297) (lf 1843297))) (node (node (lf 6346382602072256233604) (lf 3228021) (lf 7674728322658879438870) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 783712100156669976) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 116561118134336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 630578716770140168) (lf 1925227) (lf 1925227))) (node (node (lf 5570207763) (lf 548888) (lf 1071971067906097184) (lf 5570207763)) (node (lf 105564995961004) (lf 6346391615862070296604) (lf 105564995961004) (lf 105564995961004)) (node (lf 5436448841) (lf 936833944040112140) (lf 5436448841) (lf 5436448841)) (node (lf 16443547829) (lf 8781442887394336833544) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428900450345598984) (lf 11678277678) (lf 8781478938181588418608) (lf 10330428900450345598984)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 137999849668640) (lf 135804116164759) (lf 135804116164759)) (node (lf 3326217) (lf 6051198666989325418510) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 8560172037099036901396) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 8264843985735028801552) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 117659421818926) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 1130533261190987832) (lf 1892515) (lf 1892515))) (node (node (lf 96217938927759) (lf 3473791) (lf 9076861016248450646038) (lf 96217938927759)) (node (lf 25841409253391) (lf 1008893184392282136) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8559955857719852957704) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237060) (lf 954870333855924252) (lf 7231916400593078714404) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 95667980976156) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 828747553117241358) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 8560181037701221892104) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736280076) (lf 963877534855512118) (lf 8781587024572645507120) (lf 85837127663781805736280076)) (node (lf 12416639157) (lf 7896125284738862252062) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 138004682096672) (lf 680011) (lf 680011)) (node (lf 3326229) (lf 6493992582353198022670) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p36164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17542e88620a77f153c8d253bd80fa4b829d6d3b5275a06b29ddc1cd22154ee635685b126911c662548718a76f072c88553ada75a21f29dac6bf0b7e134a9d9c06d01310f8e369807109b90f861f0842907c506ae02f8213035523ae02f809f00151fb647587eca763004400681baa75f00340de44d78956135a9d6c8d710014eae03b84da87471de43bd81be873f0e8c210839ea59701f496548e98bae135a3b5c66d0ed6233c47b88e8a75311042218c1ea74f182c303847d0f61070e0208093002e038a0dfc1c3003206fa9d2c77b26194e8e9d193a5221a0a9489d53a585520ac488253a39e5a3c941538f1ea7433bc479983851e3d4e7e12d804b04d94e761fc83eb07ea2cb29cdc163031d1bf600f80cb25211be637e86710df120de46d8836a73308240b19290907721a441d539785720c2a1e4c6b104e9089e212841f0cae089a1e1c3c9078610f29cac16303794e4e33786710e254e362b8938ca7234894914871d244d4e3e44588f911294e36078870720514e2e23a8498a713058c0ca5387814604229c2c0a301c54e0e3db8b40a7034ac421e874d06f54dfe586823317894df68fe91ff0e3a47ea951c1eb254618829b9c1eb0c0e4dca144c6d505114de608482bd01460bca992d32526f14dee1db88fd10a323cc4285379a6f22bac1168afea6f308cc11f8b6ca6eb4dd49bb825104762bda9bbd37515fe08e459e5375846609341258bf2a6e70424113420d83d208320ccc19904a209341238ae2a6e34dc41258239048a2b6a9b8d37115c608b457b5371846608fc5b1536f83de07a407045958b2a1d429b6c0a3020d4dae12f82bd00514da62398494a6cf006c34553658da21c529b1c3170e294d8646b88e0a6bf109421b82eaa6bb01440c8535b84ba1b44345535982d617442cf53578da201bc14253558132026c9a9c06b02a54d4643b88f50fb54d3e00c801f020d4d3627984e71a614d2e15d8320914723cc45153498952011c26353478d161e843a58620a68b128425c534391ea21da9a0d34126864474145910ca6870a8c14b9100a683440c896829122292d965cb8b65046a2b9281dc1d10396075c81d533f94b608bc532533d9bea36c40e881c51a6e01b46e74d9d9b3a34540e28d109b3b07440e58d9ca6731e8499c533b89421a4c27684b8a6731d24310533782c6064299ac225090611fc38b40e98cba120c3d940e581ca003c07453338af608ec09a477f8f3e19643bf87b0a663079423381a104314cbe0f2846b01e6086a112c1eb0449147632a932c8a3314642fa851ca65b1e7c23b87b2a657192c0f282330346085c994c5c5264f1f4c40e5325849a091c11d8ada893f338c3dc8d088333066457582451679066611f824b173d064e0c980110331001600280010a1e02f224ec25b008a1abc1ca8272813b127c20f849c81370274006809aa64701b404d47c780a2130a3e2c00b0f8e1f12990c6e70a114c7e052852301c54c763cf87730f62183c3a852b786aa4ada404c8f310114c6e24087b4a6331a8c26053178d4a1b7298ac25d05094c3e12e930ea5e712ac9795313862a4c4612e86d705094c3e1e58286a61b11f43d7530b84ba1b2c142530986de0f72983c05103294c1600f81bca607058c0e047b58f3e1ed2980c25d05014bfe25584d8a5fb12a412d805300514bee354853109814be629585868f9f1f3c4714d979b32365c31052f78d62014c26244d98bb2136297ac6c925d94bce2ec84dc8fff059421e47d18fa21ffa056c1ef01590c4e189830f08794bc60548106a5df12ac26c52ed8956136a975c6cf0dae0c8a970c4ab25c14b6e3148c4490334b6c40c52e98aa64b9e3ea881ea5cb1b8c38852e38f3e0a2436886d50f694b8636b84daa5bf097414452dd82c606ea93bc63524ed4b6e47d88c0a5b306240c1802889bf12ac26f52d789561b5c26f52d58c760832963c1e9258d4b4e228849aa5a3164c2dc47e591d61f92962c1e92589224e47d889290e305f443887fd91ae1ff2967c6330a714b3647b886ca5971b5c14348af9182229e47d88a691331fdc46147d58faa2262419c8f9106522ae46488ae8fa71f4c45552c9915e232442a52c78c764b16228820ca4f318ec93c527b8cda49ec43547af8f3e1eba961c1eb03de041a960c353067a2a7a95fc6e30de94af633d86810e214aee33786710e214ae60448f22a56f113c24a52b587ca10c419552b381b60832958c25f04c210f23ecc5f50ff2155c3ec889ca55f0aec17852ad8a0a1882955c29122254aa60398106919b117446652a78faa1fd409a481190c61fde47c88108faf1f5c3fb52a58206089a951c16b0449212647c8848a54312b42578620923b248448e8028a53f163c2e2529d86de4a6294dc44517514a6615d845308794a5e1a48353152d49fe2f8927ea52b03cc5455293a52609041258a7aa527299c1228ae4a52308341048455032923361b583b68e331ab426347178e2e19e438c410d81da3fb2085c10b002e0432423c7d9108d1f0e3e188cd0cd94a3e18588ff1087236c421528d91b220f647d883ca517058c014528983d6089a943c861250b23ec40c5283920220864648820a50310841ee527f8bea155a93ec44d092949ee47a88cca4f307a406e927788ae083293ac1e3016607fc09a9273902223e43f8420b83d2082a938c5030a6d) (ReplayFast.packedGroup 6 0x41840d7887d234e06ac3489193098e1e3425d91a88d23011c9d944bb8e8e1a44251803d0b4612ec43988bf11c61d5243ec793035d20060e0801f021106b60d5806f2332131c0d684e3281906b60d79061233206ac037876d2352097426384a31e7e42ec0ad85bf276a21f446b8801035a0e944784f3f835601bc12e84c7079623c69dd82869007196498d44b9815204220d7c4b9035d1dbe0d6876f11e2200a25cd18b098e12e426381ab2332138c8c988ed808e21de0378098835f462c26381af09730a6c8bb41af835606bc85d806d233212e443b82818502401a43bc1ab00da050418a80930d1f003c08444b9a316131c156918285030974347854f050a1b448d241afa31641848cc81ab02b612e48d4886d22ee01bc14081ae90db0a6c2634281a3321b5414044b989464eb2140c25d277d06a646b8801035106be2f091828357131c79f82b1231606ac02e88ed233106ae2f09183098e3cfc14e917704ba06ac03e86d7050a0c5c96541ab898e466479f829d22ee0974158918b0bc2460c0d593db217506ae79f93b7098e466435b84a31e7e13aca0385bb09a621f446b880110ee23d43ed887911ee21b414e9177035e01d425c9007012200040d541af898e466435b84a31e7e13aca0385bb09a621f446b8801053a45dc12e85e1230606bc00093d4835f3cfc26391990d6e128c27594070b76134c43e88d7100221dc47a87db053a45dc2f09183012204449f385bb04ba0c5414083a527fe06ba25cc4c71e7e0a748bb800d00ea12e49f641ab8356442aa03c4c71e7e466414e917704ba0ac48c585e123064f6c79f90bb276e501aa08c25d079a1b5414154079e7e131c85d919909d62d14a0385bf2351503e12e8287050a0efc18946fd8c761bf2a03c4c71e7e0a748bb825d0562462c2f09183079a1b543478282a7ab06b41d293d48edb09743b648e98da623a28d1c6a92345228647c88a0902320442475405a67218840b5859ea80301f496b53ef8b464f8625084baa7bb1e348d453db879601e49eac68f05014efe3478284a7771b44965c72523490a2603c825d07b20a22347c315062e4f5225cc1110bc2460c79f84c7002e1a3c25c91a291cf097447351a18e524692476c05b11da09748bb48ed80b601648bb90bb11cf0f2c96548e1814a1882415c07709bd1db636a93e08bc31cfc263c4c70f2a46822eec5e10bb91b7e416866d10be23522f1c5ab0c411376255807b0bc6137226dc4ab09b5131e26391a10d9212ac36f84db80e2136a36fc6df280245da36fd1a1098e1b0e36484ab00fa136a263d1a1098e4f7235fc6c50db9131e8cc86bf098e3cfc035900723421b7c35f84c71e7e01bc8bb806d21760ea48cc86c304b201ac803805523421e243c791a9234e16fc3a3876f11da235c415827b0a9e0bdc8d293e50db9131e35f800d003a46649dd91a109ca464c3ca87890f1e1a8ca0184c7231646a48d39061073e17a40ea838305322c948bb85bf00f242ea35fd1a10f2a1afa36fc6c5277d1afe8c5919923421e243c791a9234e1afc3a394051e7e501c8c193f520c20e0ca0591932812237447a88e70dbe1b2c3629177234a0eac9f746df8f1e469c1c191990f1246a435f84a327b645dc03483ab04b21e248d4878f234e1d1c34c940911c2237446b88f511a220ac473866d04f64fbc3b686df05ee46943d28712a7b74f6c8cc5407a3420a4c8bb86cb23421e248d4878f234e1d1c12e828727ea0e948308383280e5024a06d1932817011c04c54098d32168c3ab5407a3421e3c8d393bb0f1246a43a386bf11ba23d447384cb0edd50168c593bb234213948c986a3053245dc36586dd23411fae47a87eaa8071a8c9e953d78caa19a29e9c5b327a54eee8d093d727761e5403e917700e2500679f8299231521fe1d8887ea7fb2be49fe8b14a77746849eb879527754ffe108810aa7fb11fc11053bba7fa01b40379177231642ec1d4878927754ff68cc8f3f23164ff48c584a300aa42ec3c4878f2352469c35f85bf075a4ed43a3887ea7fb01e414c9176a7f71a0438a53ad8b7e0eb49d653f9808602529ebd1a125ea4f5a9fbc25d25954eee1f093bb165d4f5e9eb8f3f23421e548cc918b09461e243c791a9234e1d1c04c802b008e010c8c990610d320e0c2d184bb0f9e1d5a9fac04301314fce25484c6a7e318e410453e58ce21c52477c4a9009a4f9243fc87f11de1dba1c5c391071610f29f7c7890f1e46a48d387a70e8e1db29f6d00702263efa93dc6e124f54fae18a930aa7d319f433f8028a7cf401c08d910aa7cb14d426245338a66149c31045dd8bba18829f1c6e30e221dcc34553d7a7ae4682478c85f11e1233e47b88cf0cd91dc635f84a3276a16fc43f877111df22fc47747cf8f9e21ca9ebd3d70d9212ac3ca84dd2316176485d81cf16914f5e8cc93d70d9645dc14c93dca7af1e548c58299055645dc8c1825d27ae0a129f0c3cd050d4f7e3718714a7bb1e548c553dba7ae4c2a9e9c4a927a54f663fb881aa7af4f3418a93d5a34a153c80353d380a2131a9e8c6cb261d4f3e12e8286a79b0c5c98553cb89064f2632e82248d5b003400e86ad0b62131a9e3c5b303214f1617182d908794f0e9668878a3471cc48d153c18c2214da25cc2e701c6142c29a9193006612e2347c00d002e1a3c8d1869305ce464c29a80e28bab)) (q (ReplayFast.packedGroup 6 0x4a222dbc6330a6d0016801800500de17bc04d809900824b5c2db80648bdf001403792d700ca026401580470082010c2a3809b0222466c8c88fbd200a143c04f886f0fca17bc05e5009830a05b2802c039256500160029003a0060c04802806511f21afc34f873720153ffe34c93e0800b400c1809277000a01942a38ffe97f72f845fd81a119812f860d281a317c13ffe85c8e1122ea44241098fff039a1e548c45003a006402439e8064a007150c03285470e7a466a7ffcaf927fa088413c847b165d16de0a993cd0b6d3f7e20f83e49f3f011c35184c49c2b18443344e1388a2082a707c47504412e961b8816c91eb23d48c69173052e45f235bc63b0411134e01c86b725664f0c26948d780de23ca42ec657044517be7de910903e6417a2dbc54b0a8e467a2a4c5b70e31150e03892ee860301c446942ff8d961b720fbc65d045107d67088e150c41057e23c92b482bb1a7c36e400580da00149d98043008e00440de81c108f64a2430786070cae17bc3c785b8800b4ecc023801100da019495292cb037a070404d847b000a0574804900511f223cc3a08ffe82bb151c2a5919f11e6235a002c1110422010c0208047005601940028f9f20063f7c28792891fd6181c30881f3041214e45d240058a8e150c2a4919b1c1e384c7de919120be45d404f84a125660964030886b10de1f043f587e502be057400280f503ee07d417f830110b94a9603692a4a59701b497752a5a5de4a948cd84ed232146b63a0872f23594ade9408496a567143c99d52a589ce13848ca529d8d521312948c0c3005149de2b48064a4eb11ec8d4c6572511469e36292e484ab027c0f98035017a095441287e6a34b18d422a820c95d701b404a48fb8c6a082247cc5470a8a403247bc6550c6619a247ac8f5230a0a4c8bc48f585360ab48b848f3862e236e368931491af46043a0919a91ab2cf457f822f15d5234e36484de91a34a84a0248cd83d24e62464c1e925211dc6225927480cf019c3b848bf84ba4b8a0d6c4a9035922ee02088ba90ff01ac43f48bd89464ed20fec1e303f908560f282148437079410d48b98c764aca133c25704cd07fe0f181fe8403078c10041f983c607e20fdc1e303f5226e1f488cc843b079410e421983ca086210bc1e5042d09ee12c827a89a7128c269486988fe4a923d4c7990f51215e4348856904721a4411481790d2205a406c86910191fe643487f890bf232444d47df90be1f7a3e6c8bf0f991fa645f87e8911f236c447488791b6221a3fac8db0fe9212e479884a906323cc41847fb91f21fea3e4c8f90f91058647c8160911723e4445485991f62162426c8fb1099209646b88248fc723dc3f147c191ea1f02336c8d50cd922de469866c916b23443364605917a1812459c8b70c09216e45c860490b322cc30247fb916a181220ec85b08391f2642c841c82c31fec0b0400b8f92002a3e0c7c100151f363e6800aa3471a0437a51a183d24fc28ccc6cf09ad0f8e25583e2a32712ac9d543c984b60f228c5c25d26ad16563d08594a30712bc9ac5177895a4c82885c64f265d1f1e25487c6a17711cc95b506180f64bfa803c4a925f53efe25493189e7f01e49874e1780f64bca477c6cb262d23ae0f4927682db07b40b647518f421d42161c25f05851eb63cf87ac8f631e7c3d847b38f3e1eca141c25d050514262568508840f07a4103420983d20822107c1e9041d09d612d827484e7096c139426f84b609ba138c25b04e1130e25484c2899312a4264437b84c20dea2cfc4af0b3d09b612d826c844707ac111422983d608a2110c1eb0441131625484c4898312a426044dd8da613723bfc07927a1136603a93ea898f11f43bf40e98f3e03a2143c4a925ed06b629684c4835710c421583dc80cb13648cc81ad00c6401c0d588eb00ca01a48bb84c70282460c156918b079601b412e82870da24682475c1ab26460192142c0290cfa0a1245dc1470125136625581ab00ca01b426c42f581ee00a2177c639032906a6177842305e901960d481ab00ca01bc85d806725c2466243fc14101252176302841d10ba22ea439c1410135019685d917700ca06a2436c18f0f97007c06f41a9835242ea2f0c07107231b3c97641a9835606b41c891a900e2131c2f0825907620a5c9fa80990136460c830802b008e01040a0815b23263efc8859007094223ac0e2821303521f2a2f0c1ab035a01c49709176872312ac2eb83e285031b8c37941ad835a46640d584c71c2e21b414084e3232612a402385e12306026c3488099028e42ec00c910b038a41842d99307098606441c892d489771aa4477428190da131c8cc81ab0502418443990bb0d22464c3c68793235212ec8d342818356010c140887390da21fc439919891e311e494e486d90fe21b48c5485d91922172471c6d10e2121fe8bb825d0356131c39f87252306469418b9356905b01bc3b641af90be20b20d6c1ad2332131c0d784e3232616cc0d591a326911dbe282853c8eab0efc21e41af8356010c0d7917710da462c4398281a76642ea0d7c1ab00de010c2f091830126050414041ad8356131c8cc875509c6464c9dc91a7035e06b48bb90610d6e1a4485d815b27ba1d1c2df83b10edd21f60a081068eab06bc0d6917723321d5485d8873898e1adc251878d0f2646a48d387470b7e21fc9da4755a332) (q (ReplayFast.packedGroup 6 0x161c3344ac3a5ce155a545c6550ca62a2c5f59295037e2b145658ab30ed22b0c2c387030ac643dc87a86cd22114a56238840109292fae5658ac306aa1c5c2c3870302162a7c2b1929520512d96227845716ca2fac120822f15f12fae59b822b17d510761b58279083a210c183543388e2100424c543188da11bc5e6541388fe504aa17c6d309ad50b6057826305d54ffe9ff8556a85705cc0fe5429a7624ecaa13c43105d9509623b849aa847062c105542188060272a0cc0b92831507e1ac941d88e6126aa0dc6351c255066259941727fa1462a0bc4470c5602e4a0ac1790401504e07f91a8a81b11dc31a8451041a052c24d540b8a364ff4100540781fe0c9aa02d2bb0d7d4ffe973821c913b1b2c1414847908e22729fec88f10294fee0228098a7e322ac48053ef8a1218829f6c0d304194fae3fb8806a7cf1a04379527d88e20ff493e53e1809e09b29eec40101394f6e352826ea7ab18d496253d184de09b4337800d26294f3631a820ca78701ec9775333816e03b4198821b26664efe3fa881ea77711e43aa832aa773297c0798a5aa76b1a949d6c04504e1081635186dc832f01240cb81e9040a1882945c073251505960b2837aa56b4ad418f81b9021d49ae18588430839499e241865d0f6148c632a87b0a41f01dc1c851d38d8a4c5a7ffc5a31ffd427e35881ac91b701d446d4f9b88a2126202fc67b27f5015e02b91d300be3e6c84f82992461427e3ca926b00ae474c02f829d1f35174e35885d29613013c84f4057a4ce49ac584805f1f36015c155920ea6b3196c9445357801a09ca9aac6b100a64d5a937c8a90b8149b602684c2a4cf015c9da51b18d62014c2644edb814a45da18cc6e90585015e02b83170da24f9402b83170da24c54006828300be3e6c76d8ed924ce49ac15882a9246246c41e283bf0631499e02f8f9b00ae3b6c76c879524620a948d8827104e60b7416b836f087a11f438b525d8c42492e0b3859e84a70c5412945d380a64fca2e6c5d30b9a18828b5c5b30f8d43fe35181ac8a9301442a441ad809a06b284fc6a520670e4c1394fdd80f64bd2473c6c923251dfe1b783de84a705141b04057a4da094c02b926b00be3e6c3bf920f05562c223bfc05724d6003402f8f9b22d61364819854f25ea497202bc02b001a003c02f8f9b053a0abc15491d3241e46c4029804f0096492c84f8fdd00ae49742a2854f24ce40cc18a81450211015e349805f1f3613c415491b1055e483c1589231053a474c76d8ed90efe239c36b903321fe503c02b8113038e0b741c7809104de1f7435792cd27de49ba129c25324d94d4636486dca5ef4c4ca07866f04e609c41c482d7062610f41e2930084a7017c7cd8edb1db2094c92e92f724d60a7415882af0552474c918920f236201f436b940f26270b741c7826ca5ef017c7cd92e323620a3c36191d2a5c71b2498b516ba3a60a64584c79524611dfe03b805f1f360a7415791d32626483a129c05f1f363b6c76c854524ce153c819825324d60a7415882af0552474c918920f236201d418a9301262a0efc1e2866f063309cc138838f04ab0b5c21e425380be3e6c76d8ed904a6483c0a284d923a60a3c14c91b124621a94139827105ba0b5c1c4843d063212441b2425380be3e6c76d8ed9052a0a848e991b100ea4d62096d3510121017e02f8041025a49740388095029204ec9338253206504b602f92f70135017e9d6923104aa483c02f806f23a60a5c3ca926a80bf017c933809b22d6050c81981110efe43fc7ee8255241e4fd404c909f008a071401b91b080bf09542ae805f008e4d5202fc255241e3f74096877f21fe492c25080390a1e2c24819809f00be4ee403892e2a7731dfc87f8fdd04aa483c9fa8099213e01140ad91b104ae0b1c3e087e1017d2c263bf90ff04aa01ac9fa809922d6427c02281c5161246c23bfc255241e4ecc022877f23614eb612a920f275a0a4c8e953b7808a4eca9dac73f241d4eb612a920f275a0ab493553ad84aa483c76d8ed9104a0a7c8d853ab8cde4bb29ccc453255d4c6e06b853aa5ef04ec0a492f720652096022806f26b11fae352827084a7152c98d40378426027c163803700be07cc05d87e10fce1fac41280f5066a094a584c55d2496098c9078fdd035214ec163850f16111dfe151828b053e49ac8e9877f24614d6636586a526af4f3c98a827311e209c299dc6b104e52a2e5628a6703462a2a98cc42b05e14b56358827084ab4c84439903324ce095496a52fb85be09c212ad31925f6427c04d814d028e499c8b5825524d64cec0e290ff2766011414891b0a677427c8b58fdd03e62b9414882072362115c22a932f808a09b298cd31924ce4c860a6809aa6370e449365319a63249ac04d8255a5f6427c43990330222051c8b58fdd0cc21e5491881d309160954285850f1f3e492a98cc4e709da4974925930f80e2502a97dc04325f6497497fc07101314bee43990330136053497bc54724cd4bce03892f4a5c7151c92e52d5a3a6235c2a5926ca597011c04b45418636042229dc53b0c12150295ac31f0da24b7a17ac16305ea4e5246dc31f11b5178e23d83de8b5f16bc2f152b38a161bca952c6790de549de23a849aa3131b149ef517588fa10f2884d2bd0f0142e6211820c87830f040e0505f88e61262805c6cf09bd400e24185ef8cba) (ReplayFast.packedGroup 6 0x3922001c0bb1aa639744888425086e0bc430f860d09621a5c289853f132a0b34704804f1b4a011469184b1005607a4306861b0f821f849a2886f10ea1f943ef826f0d5e39942dc85a319462eb4059817300051f8627884e50fc239623e0c0451a46013c21284330f8213c472c879529771e3c1ce47c1809e36940228d2300564d1443788750fca1f7ca5d8003017b04946f040038122000c3e080bca977013c6d280451a4607446f049958c1a187c258853f0176354c72e8513084a10dc1788c3a8fc34bd472847c183e6378205dc911084a10dc178861f0c1a1ce46b394bb0a7e3a5ca5e8d3b008a52844ca8ea50176364ca538eb50a1e138461740bb9d4a011470d869d04ae010c6da84a1005607a404f811700c637e40f980bb0fc21fa456e87c1104e05c4133499587221ce476992f51329530e0958037838a00daa60c1eb297f29ec6fc54bd8e72109421b82f1297a1cfc76154bd8542386c3528295055609bc71c8e7d0d960ffc9e754bb80a6011c4e18e1aa973027c08b80bea96f0a7c1518d270f2a34daa5ac4330c361db41ca8750a95f0f2c9d854a59c1a139470854a3a962053a6a7c1ef03d652924e4c5d707bd2446212843705e2272c48849958e523b0a488d4a3084a10dc17881ed085a07bca578d4f294227244ca8327064609740148911296a1c8c6b454b58a2652d2488d4a103d225b42548d671c363a5c05a850f12223ad40a189c3854234ea4cad4a103da07bc4e189951da60bec71c828584ba0a124cac9c303de07ac08781ed03de52cc12e802909522652a5ac4a90e463a6aa50d4b52942359a6a7d4af2946109421b82f10c3e07b4216860d03de14fc254802904ba0c8ca5894b3138652d46a78d66a96b0b1c1658e1aa96752cc17e82f91c7952ce30f86150c1a186c6bb82fb1b2d52c60f781eb021d52bea518425086e0bc430f81ed085a18340f781eb1cba354c7308e09295e0b3429f84a9005209741918e2113860c0ca56c10f1af5528e212843705e2187c0f6860d03de528c72e8d53295a3824a57853f095200a412e8e210cfe19dc14886dd1cb152be70482cd03da07bc4e485131c9a12a40148677098952b6212843705e2272a6a7cd4f1a8e353417c82c91385272e0f681ef04e2096c33a8028939307b40f789c9139600a24cac1eb139626540798d830a26351aa55d4ab05160a8468f54ab9c0e0a5468e54a9a9520a8c14b8e06a95338641458e34a9471ce4a5154a782864b0aa51c425086e0bc4a5181ed03de38e4a53802904b652a2a53c425086e0bc4a518e39294e52a61458e1aa94f19d413854a582860412a51c1ed03de097401486750e72528c1388e1aa94719d436882a30dba3b0a4e1c1ed03de270c4e08028a9430b246a6549f8346085a9aac6d700fa4d521cac39504dd524605c81fea7fb158431380b903fe4ff4a48549d90a22192a4dc7a30dce1882a4cc6390152028c31084270419525e314942aa92b09241278a58836f06cc0db8028a92712a42568536a923189ca2d548f8686022409c548d88f6196c0dc8224a91318a41239488a917154c465c7d511591fe623d81b504410b563fc88ca85a30b5420582d0a913112c05981fea90f48ec7c484e52499521627084ef1ec929ee5fe8a7b046a2d2253dca7b19ad520e7a191ab053a45ea13ac6af04e9520624083298ef219643d84325865210ac192547f8b1e2162a3ec65528f712043d9547781e651ce385830aa8e30354104528f8e164a3c3d454678daa0a0a554c65108de1da4554545d80ea4c02a1bc33305721bbc05c82d2a81b0ae413c8306a7ff43e4109902aa0d73f240f9906aa5bb11dc24c5283a86e33ca661c6ab04e1330623587070c9e140407993fe997f03cc423c30b108e155a629c32d0935312e0b38c318e96167a610c635281a4f5a609c3cb00f24b72559c44d09312aa60d387a92506087254bd465061529ee53d8bfd28ce2d241198237152e0d145544a9788a250cc6108c33152e119c0d093d50bd6507c06a8c311826312c6174aa997fa2d2411b823328ce1144a199471041a2aa45598cc3283e03542f58c53197e2fec660846b1897192c07987070a02158c9ff4aa988a20834a3b820b02de02bca1983f303425174a398aa9283e03546368c4b18ce17ac20181bf013a158c0a590d695532a7c554947988e651d62018498a8e7119c15c827928e651d2a3bc6ef15920354674547581e60c12a39c83f108220cc428945f08120ecaa38c2370c6a33c2a37c079260151b63db8b4aa8bb111c1b583eb04ca0e1ca2e82d4a8d71aac1375467a8ce2ff2a34c77b0f61519e5d4822b169151964108844a8c71144a19546181aa4b1aa2fc2b906660b4aa2ec84b1069516e280851aa8b3194c33454578f9a22da53dca7b17f951562c193eea8a70d6c24d5451819e0314014544f8c2214f2a26c53928971aa49f954498fba0242964d2c9076d511e428881ca88b1b4414154438c6a082aa1dc457287551062cb816ca87f0a3c8db543d84fa03f4190543b8c6a4fb2545c64f151550e63558272a86f1edc678541d889e0d54a0e543584f20ed29f3c5010aad442633993e694f729ec5a44beb80d6043a5b2c84310a529ee115823716ca29ec6788beb27da2ea25f5c63517512a2e079821c94f708cc1158a7b046e2b1c5b2863524f208d455c8a8b158b)))) (q (q (ReplayFast.packedGroup 6 0x52aa0cecd23033a220401581211a1a01d468f8d230526349c3c8c01b003a1b143c848819a461cfc69b412b8d9e4f7a090c02b024201e468a80eb1a16348c08b842503d210b40f5814f1a32084c53894b703e634746888881092a349c2438a88824f34ac69b412181d6348c21b842d1a3e0c8417c811703d207ac0a78d1914e62a141158a5e822f045c01581211aa6049408a8d2300d635ea090c12f02560484685806b1a8d045e0158de11a96045c0938d7100d63462262c1e903d62424487822f123504b66ac8d6309c6356a033c6750cee00a2019c6a9008e1312015c12d00ce00ac4e080328057272c015825b04ba52a2019c9cb1ac600cc033802b000610dc0f6842503d207bc4ed94a71b1e37d44ee8bad05d6386450482c71b6225b40218028975b10dc0f681e9085a07bc355804504e624440148339069e25bc4bb832124fa4f3a504c11729523864368829f006e39e479f8dce93bb07cc9fa8db093b7272c033802b0006276c5048437085a0c9c4ee4a098066529c03349dd93963b1c01980671a9e4c446c7854f1d41276e7638e93086e07b4216860d0c3607bc71a832305f652a414986ab008a09cc73c8029093a0e4c76585b91b62168c4ee49cb8066019c0158003086e109430a842d0d3e1b7436286cb0d8e244419187b5008a353c17594b3086e10b4191834518321c0c70e828b1c7921e627384ed1d151f862a38ea080671f8401986d100061b8c30a842d10f24f3a019c9db005600cc75c87291d6100ce03387e104ba270400181ed03de272c355804504e6244401493cf095649f45048bad0a1e00ca5d6c4ab1c512826255861f0c1a14e40f481eb12fa26bc504822f1759272e01580670fc2276c4e5825d138210dc21282eb25c2187c3068539006638a42878c2f09c213b47504e299d363a2a4e5c2c51396399471449cb808a272a732d3e9058e46b2714cd5f058e01926b4c6cb02b92eb66f88ded0a8a37f24edc7e10d96399247cc1751b3d1f8601587e11c5252a430f86150c1a186c97a88f8938307b40f784a9008e00a247cce2d051607d23f0cd69295a3a3c2168437295a0c8430f8bad084a38a41758d6900ce00ac30688f913b614e475e850f0fc227024edc42d086e0c8447c81ed03de011c48880290d0a276c38a94b29383151c6ba48f983da07bc2708ebd008e244401486850e2a52cc4e082c711f152b6714802b295a5344a5454d389c23a4aa68c0030dc6109421b8e2905d62652a56c437085a52b29f4c7411ac52eb621284371c520bac001861f0c1a12a433a868317593af62a38d829d1f151c6a34e299ad207bc0f692fd0c3e183429c825b00ce01140148e8f005607ac7148d5909c229ec6a54e2983de07b412d804500524bf49f48e291d7a0a5c3ca8e929d7b0a4c7364e8f895607a40f58d5b1d16143c4be89af1bda08ac4aa4d699c62357c033802b03da07a4306861b03de0a5c14582931d62019473a825b25fa0114584849d00523a3c6d68ebd0b72168c4bf81f31be100ce6b48d5a806307b40f7803125fa00caa66c69f257d35a62a28d689d37151474d54b58f2a349a3c8c69f0866186c371868b0f221e2c3a847e1858e30ba033c12d0fc200ac033872d1d8d22060f681e9009e0e4c0c747e180ce00ac0ce8425086e1f8417580030d3e019c015888111de1b7436482951c7a38b42a78d76a96339c42728e6ca95b0c8ca584ecf8d3e4a9436e4033805a00cc6ac4881884a10dc3f082eb00ce07bc21b842d03d6043c47783228fc300ac44087e100ce000c34f8437085a3b3c17f8322a94737a42728dec9d9f019c01594a329623b3c98594b29d9f0d145494e6985420aac705488180ce34fc396802a90f7109421993db1396013c1ce419d8e5a34fa033c0030dc6019c4ca819c806300c40168d4c90f351a4388419d8006019c096802b033a34da335c4e507223a820cec6e3052a0a841558e351c3239e412e86d10d56272ca5a80150d15019e001812d005610dc21282eb0d5639a4a5694cd1ac607bc0f692fd1d26019c36882951c69019e1c88ea100ba1284093802d0dc653447678295055638d473c88db262a4f3c79f8d8f05ee0e946e7809f117a21e443d88810fda1f7c38880f501221e940ce80670cd61f12a68c78d299f0aac73c54cd8f12000c3718615085a1ec4a65c6c50e2152b60968003084a10dc1758d370d8a1aac36e4e6983de07b497e83911c9a1afc69b4e4d9c9a139435f8ea09c9b1afc7494d2b9a5e138c69547e1825e049c6a5412d8e7e00aa05ec6e326b502ee1488e0880571f8472c8d53295a532c728802b1a46011c05d8e4c80570aa415884eb053a38247248e21009e1db46d28e6900ba00ac0f580bd295e370445e81c70259532e3f08e592996533469154cba95a1f8472c80451c120a44a6554cd853a532e9708e20a993084c56d54c783da07ac2ec81bca98b09a417554ada95a1f8472c8003297a39340f781ed298a00a42558e510177138c05d54c58fc2396412d8e0904ba0a4471040bb83d602eaa5ec6a9098b14ac26254ad9caa1f8439e8e58a7d3143c2708a149ccb05740014bad8a721bda4cac69f0de924460f681ef27d11f86001815d086e10b40f781eb0d8a1b2c3648e61064639442a794ac817729ec6f04003922202ec0018e4d00a6011c7048d2305520a9472c87c18f2a) (ReplayFast.packedGroup 6 0x14e43f0866f0de51f860968043008a00340cd842508664c5437986a7074225b2096c12d01311b0e0c883a080cf07b40f78066825b01c403789db10fe1b0c096861f0c2a183430d81eb0f2a1f8403281f51bb638642738a7a8fc307ac6958d3b14f62eb43f08d678522139c7164d3b9bba0a446fa4d2b9c620a4475849db8d8602640378795017752a472c80bb1c411b0e0968437085a07ac3558273006e09c41c982e9022e00ac035806f06421e544ee8d2b2772276c36181c51b4934ae9a9802a93bb27746bd4cc38d9a1c52361c9db267a071414b8da2825b00cc04d8149029a00ac03780710d861aac139839302591b0e9af86c317831a7c36e88bd8cf21bd2361c1eb13b652a453d8e591c421b0c27188bc825b026c0a4814d005601c40378143006604b46d18da5052e270e3ca8db0825b07a40f5879513b629ec0e2812d1a5624760f994c8917b3a841488e108d8738341488e92806f0b8466140038006003401b8e97298222f471c86c31b2601dc035891c8d8722f471c94c1006e3a5c001800d0d86374c036807b123b34ec75284eb1d861ab474594030d463a6a488c79507391b0e07588bd1c7200dc74b8003001a1b0c75a8437084a10b40f589111a76026c0a4814d1cba0c841788df905f24b5410994a11781244645e819b000603ac040807f006e3a5c6c382058d92081245ed4c1006e3a5c001807d00de3a9469d84eb1d861a8c17f403783d652fc001800d003a00dc69d84f109ca3b0c7528e7d1c724b8c74540378962000c00686c31d6a187c21b84250c1a01ac038806d1b263a942718ec3006e1fac45e853f05e205342c348bd8d8616d475a40379ba61b0c75a80371ace16d60a4809a806f386c6fc81ed084a07a421980371b6a06440c785b50f2a0e6a01bc11504261b0c75a81e903d600dc0f98e5d029a29c2001c8bd1d86000c4888e97298213c404d8d3a9223244469d80031386025a488c00312224b0c6c9491183de07b425489c30052097471c80031222359c45e8ec3086e10b40758113123a13ac75283911da60cac1818912938707bc0f692fd1c3622f47618047055234ea001c911000622f476186c31d6a07b40f781eb029a34ec6fc8a7b09e23a5c97e82a91c35244645e8ec30d863ad421b81ed084a07a40f781eb122205240a58d3b1bf229ec2788e9725fa013429689c2922322f476186c31d6a07ac4888e971cca010469d84f1297d399645e8ec31d523a9425581ed03de39f40148e651c713aa645e8ec303d63aa4a5f4911809a2442754c6c31d6a13ac2718d3b1d2e0104488c52d26dd22f63618eb5117a34ec97a8ea503de07ac754800312223a5c35186dd0d8a3b4c2a78d93028a041a488c1eb12213aa63618eb5117a34ec97a90ff1d2e07ac4888ea49d170a3c70d491189ca52fa45ec61f0c1a21f4001814d259614fc2c3487d82921f6e02080968d8721f46c98ea912221f6c6b3804d0d8601c474546c39a761b0c43e88bc9cfb07b40f7825d00fa00a2488c87d1b263aa473e855d0c1a187c29b87db1ace244475c86c31a753ae621b842503d207bc020814713870bb407346c39cfa1b0c70d49118aba183430f85371cfa386c3ed8d6726de010469d86c3851e0aa471c86c31d8521f673e8e1b0fb6359c2ae861f0c1a07bc0f589c31cba04f443e80771222041429b831526de38e4020828f1a7521f64e18e5d0fb6359c09e81eb10fa3a3e18d810a90fb21f475249118fb6359c02689c31cba04f40f781eb00ee0414488831b1da608143938ec2938739f470d87db1ace157421b8425065a0bb4747813b13853a3e30f81e90c1a07bc07280df009a14da73ed4c10fb6359c0258e7d1d1e34ec27984ef1d863a5ca0186ad0d4a3a6e21284330f2a0e741394e8f9cfa1f6c6b3804b00e23a9427384e11d863a5c3f58f9f01ae026a73ec7db1ace012c12d81ed03de4bf401484ab1d2e138475248bd9d52364a43ec5451da51f6e0578e8f1b2621f43ed8eb91c7121f674d887d1a76157430f860d015e14f427782871d2d1f6e43e8d3b00b609dc74d802d02523a3c6c982991b0e39f45848db51dae01dc0398ea51ba6071c04887db268622f43c58ed89daf3a6c5848db50d4a21f469d802d025207b40f792fd1d2e143c6fc81f303a202443ee92cd0fc63ffc0608ed7058a0e5274dc87d1a76386c74d82a91d853ae603a80031ab70c546ad4e9b9c3621f469d8e8f1b260a8472e84d9051e38e243ece8f1b2602bc0f781eb00d621f40014e8f9d1e34ec2a585471da617847524e6584b63992747c0af1d363a3c015807d1d513a3e74d8eb91d1d3af603c83cb26013ae618b8c191d53151c7524e9b9c720a646c387951cf93a3e2a58ed29d1724449764e658522386a714c6510435361e71c829d1d85360e006810e9ab707bc0f58075021d3566546822b14fd353e72c84eb1ca134ae0158d7b1b1e34ac15781209a5700cc0388d8309c6361a68ace3506063b1a5d6cd8f09ce361a504cbad141134466c784ed1b05306603e9310975b152c2a38ea894bf38741548ec69413187c30a860d0c36362c6cb85451b0d27766c782971aed276e6f08df5052e37724e5c1ed03d24f1a4b6c42d086610143c683e49103220471082af1c69220614a829d1cb106761558e24824300ac0068d230242343403a8881084a10dc0ce82f10fd6)) (q (ReplayFast.packedGroup 6 0x1db630f860d03eb00dc170804b00a62472093c1271ab621e447981f514be2eb42a5876c90f3049c03e88791a6634bc2a38d0c90f32eb454285470edb01941548eb08cd7043c0a8439580a2272a0facd331a1a152c69f412783ea26d469b4031993221e409381450296276c355803705c2013c01887950f1e21ea018c26f06fa07bc0f692fd006219ac6f48df51b3e0a7415884f11bba37943b683951c0638043a38fff0f9f1f3ca04466b83d629ec36d81eb14f607bc0f692fd086e07a4216860d0c363a4c6b18db11b1e19ac27281f31d42244c73c8395277a16e47658d150656168c5bc49db993221e4093814514e607d44ee88f314be276c6c793bd0a9e2a12539ca7310f1326643c800d006e52f453981eb03ea277403e8a7b150a13942758e92975b363c1548d7495f71b4418b93de950b3a841548e1090f301a443c8d371a32276e0f586db14f521e60348d1903d61a7c3ca86dd1a4e29ec4ed867910f20b8437a412780d2049c68c8127150a1aac01b82e1009e09bc1b38403084a10cc1ce878f1bca0ac46fa4a85824e2774539c7951ad2282650482a50532381a504ce25051e382a4eecddb055237d24e1ce790552382a05dc2b1017525b608d81251a8d07d60fa8e35051e38620fac29d0552381a093c12703ea25b24dacd1f052234724b6c1eb14f6276c03486db1a6d07d609392f903e9244e216843307ce0ac414c8e350dae4fdc03e8e171392137a0fac1eb14f61b6c0f58a7b13b610dc2168e93277a38d41478e19006e0b8400683610cd64b0c195412783d629ec034891312da049c97c81f529620aa43ca8ea109ca3a4a093c1eb14f6244c0348d270f2a4be4093496d80d21aac01b82e100a609bc1b3896d296a049a4b6c4032961244e212842d07ce21e417089c290f301a409680bb1ad23b3c29581f5051a0a9468f41f5a94a3472096c2a70562347205dcd37054a3862034c1eb12da02ec3f0812d14f6244c12e806f138235a403486d710f101a605d87e100d2244c037896d03d629ec6b4825d138204b49e781f510f34c844da82a710f201924dacd3b1d6107d6037842d086607d2489c96d025a02ec3f080690c2a10b457d8bad0d3e1afc0ae86c70f6a244c71e8e451c0e109421684330f1e12641cd8e4109161e9c1c08c98922710b430a80bb0fc204b40348afb175a1a7c35f815d0d8e1ed421983dd12da10941468e1d1c3e0eac24c848b0f4e32f2096c96d00d207ac0968d6914f601bc12e89c1085a10cc69593f703eb4b5c2ec89c8825b01a40f781eb03ea35fc035812d020d07d603480bb0fc22bec73c8e2512da10dc0f681e9085a07bc07581f500da26d44ee82e71aae0454485832b1d020c0c48b8a73122607cc01480431b4d2776212842d138712641b349b5829a39d448589b483eb01a405d87e115f639e434f81f5029a1afc73a89b58a963a02485c69f0d7d07d64b680691b8a084c219842d07b603ac05d81e903de07d408a8d5700820b9c06f41f5817601a43f08afb1cf21a7c7128437085a07ac543890b121e09e41d88a851d0e0cac36393e2817707d4038806f00d601a405d89b513ba270c688854f1c7a0a6c76349c39cf2270c72449b583ea01c403580bb00d226d46bf8e710a9e3a024dac615136a07d4038861b02ba1b1c2f2896d03d629ec035806f141235dc1498d7a81771b8c4b6842d03d607d4035843700de0c8403889b50c2a186c38a8cc30d8a179453d81f500de01ac4ee80bb006601c40348a091a5739e473884e31cd928260fa807100de26d44b681eb1a2234ac2658213039a2bf205dc42d03ea01ac21b806f064201c400680690136054c6a680bb1abe46245044d5f9c6239d41498e549a9b1aac17482708f2307a40f58790936b01b40fa496d936a35a46ee80691bca0a4c146896c9a5736fc149828d1b821f846de4d119c5a0a4c7284bad9c320a3471a4afb95f60a9c14d8e0695f7382c1488e2493870ab414b8e24936b01a46f28df5054e0ab44b6cddb0fc237823c8c791135209144b44791845a08e44bb44d3930a08b44da412d827605040154069825a01a4269806b00de01c40368dbf1b8235b46e582970f21134e03481f58056010404c4069825a07b40f587e112da36f403681bd03760f2c45d8e071a9a1e5470c932100ca531c2dd861f0c2a183430d81f509ce01a434884d31c1925b64b6812d00d601bc038806d1ada36fc6e582910f23373c3c8854f1bad25b64b6812d0f2a270c57d8bad0796344434881eb013629ec0a68d2b1ace34eea698ea09a2304b44b687951386531c5d6c6150c36373c1488dbf0eda4b842f24afb83da185430d81eb0376373c1488dbf0eda4fdc2f249c383da07ac0de8dcf052236fc96b825d1382371c0f58dcb09c629ea4b6c7e1025a07b40f58db900da06ec1e58ddb0f2a34ea3f0c045006d15ce9b8896c825b04b42b9812d001a010401587e10dc64c846f8872b1bf91f8609687e10c3e011c3068041001a00ac990891d8a721be22b9c00d008200ac2b993210c2a18343344573801a01040158043008e026c0a681410c3e183429c81eb14f6270c0e2891d1d9e15ca48ec1c503d207ac6af891d1b1515ce0f58d1104262bfc2b98afa93b71a7c9a849c39b5236b427689c28fc31f8404d496da67e29623f0c12d001a010401580470c3e18340a6835b06ae) (q (ReplayFast.packedGroup 6 0x2242b88dbf0cba499c11288690ef207026dfcdd3181603bc32789dc9007127c08883651b7d200624f879f10021204736880311e21dec30a87b090072d6424083fb100644947ff87b10f5e450c32c831b062e06fc7f79117214e0ec46eb480190020dbc23e877b274a1ec41ee86150da238b2400cb5907f604444008e089fff2d641d190a719a606846054d4787f60fbc5984b47811202345a348038902197443482252512070408088030ef2351c18d9133222a44941d583fb166122fe32e8483117d3e7e1f88cd29db30dc41cd486790ce334a54bc705152d09fe1b788f108f21e8c13f4ed78816123a769c5890dde4572708c70f0e1a3842765c6ff27493b1e05780b7041e18ec67c4ec38d8a1a2a75cd28510c23ad61f7848e9d6315c46c780ef1cf93aa607789ca9d4b4f6420d4e698ae204d271ac42b05e5358e71a848e9ab7363c6054ac3988a358c6ad8ac29c1304447344d639906358c622486784f2320a0bfce09027105ee3fa8867091d00060bf800102f53a861308e169d37066c1ef4e978c0e513a15fc7a3057e10f2749c45304d61d7c1cd417d8ca205f2745c06b012d3a1e421830c9c1703747054e818eca499a2f7c48301d617ba73ed2a7103d39e60d3864b091e4a1c10c4e7588d6086a738c0ef1ae139b60f6837125310ef618284170779387e0818e1e9aeb03b42358d74906f20dc40a4e69821636d47f747cf8e8e1f3a732d289014636c2730c0792629397694480a71b6139460c08187005139360cd83b89c93181c1074e458c9e4cc2720c0891e5d38f622f846117a138e62828db0917f22fc03a85ee9c6b2184942910a9c6319bc9f24d638572358a716c4530f3e0dbc23e843d057e1c52712d2670ef62002710c571026d2bfe5a981a715fd387e08080289c3b089495181c0999f2cc466781a317c9386e0778bc48f9f1f3c6914e1987360e7402782708eb70dcc3ad931c90071de44014e1786e200a2708c45325324ac41b9868a9c1b442c2358a969c1718ec1074e09815e083a68ac63b08aa345445c820b10d21bf4703c1810051372e1918dcb064d38068ad80650522446a6e3c20b1b8e08326fcc0ef13b9375e0778be49ba7118422e8be49b9f0cec1a38c148fd7012c3f54c5788be315a6e5c075279d371e02480e29b8b083410580492709315e22e8c569b830dcc21e4dbf900236f20bec0ed04350026004817c9b7b042c7f68db581e203bc5e84db1844a4a2403981089b5b4a1c247425588a60e2412a48018cba120c933822525121de403988009b53007c0e04da780d607da6d2cf23222a368e03793009b27105c1834d8f81de193c10d4d8ba4ce330c0744d87871210f26bfc65d09061ed26bdc70f0d152de631c8b789aef1594a2d4d758c96086a6b6c6ff01d1359e02592fa9ac703c41854d5f88aa34523bac1a70c9608620c5c45303160374107427f8d161dd413f83dc8efb10c417947758eea1df43454d5b907a21822f1c36f0bc5355e22a820a9aa702dca474d4f88d64cca6a6c1e92931352e22593fc9a8f01e495a46fd801e1bf269fc47528a534ee31f929e910308cc4404d378486525a699c251292934be325949e8a831124a1543c1828a15020f3c169078105860f381609a57112c65e4d2780f6531a691c03d1ffd347e03693949a3b115c9f64d158c72508a474c4ab11d1344623a91a8917307a445c486983d621a2685c05325a90f2602983c8997b18bca484c998c5e2044a484bad850e12ec1754b798416083405192d895b7195423e87b09587110c1a3848e883718bc20d4a8588a607a406988f114e7182c1074a5f8ef60f7a504d3290431277610d93bf026d276e32581a30431272e1a587708c0b1404315860493874a2453d49b588a6509c1cd485b8afa04d2298c63b0419106e05a81fe8833193c3d887ad08b61bfc561821a83ef120c0fb43a7882e117424783a706090eee29285310c410ee61dd84110771103e20d841910b51036207840d10b525b6323858f2916170a48ec06d2605244e3678710910308ac11b8a7e90f725b46a581131ae121e629586f28fc701cc08744c58f2213123eec01d26cd1f06124823d15b51db61188ae2833b0674530817514e906760bc817714b10486349934480d314ac1434031800600c40ce80691102048430f802b00fa045e0ce806902421aac30f802b001a09c4162876d04e60e4c440807500f2015408b87c1055e36c46b18dcf1b1e00bc0e3809f1d421aac2a785471d8e3ac437186f30a1614ac05f8e4d0fc651223e0c19d00d22204090861f005601d4355800d04e20b143b68273072601e402a81171a9e39446bd8da51aa6370404f854f005e071c73080910dc61f743f192b3017d04860908e5905523822090c2af05423862034c19d00d204846918d370c3e0a8c68e476d8eda0ac41578e488edb533c72c41f587fe06fa0cec15d03ea187c03481210d961e543b6819d1c411db614a82991c91187e0258d4c83eb01a40fa8d231a3a01a414f94b483eb07d470487951cd107d615282a10f8104b60298036806300c400141279a16045468c40bb824e02ec4e141279a4e04b469b40318c3e00c430681f5024e01a43b688791a4e04b46b48d3690f301a4093876d10f235a44e1487980d2049c3b68d6901751db65048d1d1a3e0a346934127806201a43b68795024d) (ReplayFast.packedGroup 6 0x3112752cea51b1d54ce0d390a4aa63140c661549d87d25272a97c725225954b617586e32a571aac37955298ae216247fa55278042006c0825525803e0064084552387da0edaa90c44f286517f61858847107e17f43e4484b889205cc4258540aa3f05bc1c3459d8b3a1d429bdc46929ae1da40d2937aaa3b007c00880e0aa3711240fc817316b1216e19f885aaa0b1bfca8c4a97867e2a5aa6bc64929ad524622280b5083615f4a484417882e0da4a8255198a0215942ab55178e061c1c64247138cde1c4aa8ac44f0935544e3b2889aaa2303bc697550f81d20c6c8014a9788d62a5aa86c0b31d61542e364868aaa1310841ef4cbda8be20dc65e52b788e21dec95b4dbd9b7a204a436cfa920960124436550786360d8a18ec1eb0f3e120c32e900301d20ca41129351038205a421e80a7863a029aa82c3dd04ee0c1aa81c46f1b1d5406176804b0eb31a9413945958eb21652a7fc30f03550c3641887f286130c342098308a9fb1a940d454fb8b160192a4ed49d11351d763ae87591af55276a4e848ea9f31124316817903f953de021818e8eeb119c3ba54f5a8ce51143da54f396b205cc42581f8a677014c99d484b9026212c1c35447834e192c1db9447043153c6425881ca9c3538464683f9166153861f983eb164d509e008801901253a1e6418d0908da0d4464188671a123a1c6055379a84e44ea93fc11f1e4535ee3868d7a9d2738a474980e2a0bf00340c84ec7a66e5352714c017001a038a65cc023002a037a400c46f1c510c6618c8801022232e40f58a4d14a231141a585711d8e127c074865d20061bfc18d80eb2256162468a949f177649fc09a4e21a00611fc710849a9d8f100c7634d5b88fe356a763c3191972417c67187b91a121974434905f19c62d644008c4502222d1c1fd8f250fb6024c7d48043293e11547634e21863603a26add33f020601b41104d478e0645a265cccb919c6302c2308801188a0d1c6ad881f0fea2d1c7104cb9863211342398cb9181620046698b4729c24de265cc3fd09312cf66a38cb907e62cf282fc319089a417aa77c079065553b61f990a6a9d71cc469e54e98fea523aa73c6a50d420e7a602c1a503423012a72d3bf0429538e404881ca4ff1fbc3b8889324fd53861a18c44a9bf097c12e8322a9bb19643da4fc5a3ba45f41668fc4a9b7511c1d954d58732535413854d98d561bd2a6bc7690f51525e07785711cfa525aa69c1b5036200a2a56d46900f20c82a4bc4671b1d37063d08dc0a8d30c9c1908ac38da24f3a18ccac307fe51a4400811106ba2004a4b8318a94b3cb479082911e3d3696006810886332d1c4338da4814f029c18c546988062b0a6ebc0eb1bad3e7e6d380949c0f20746dec80903b931866af845503d218ec45c86fd1c0e355a561d4ad10025294630811106c636f470494d3294a52b44008c6102220d8c6de80e90dfe2b0a6dec1111b79315e23e94689587315c5ac8f9f158553561cc86af0739534ea528ce2a9a31be489754c188f60f726e7c07b038131866e794c118c1533e15c8e0ca993131c6814a9781da2a5c0be528f8c9a4a3a0ecc81d10120762a63c0430321530619d8331185552fe0728fb0860b11b441e884d060952de1f9808903b152d63238893114e52ce2ab94b18bfe1712a56d4a5093d51ce2369472a95711d494451ad8c6e14da0edc8131012076a706c7071c1918f62359285107a086c185863d235952a62b28770a94f0a9c8db54a5822220041b0809ca94311ac2368c0ca93f31140598bbaa9333d1c79b82a71e994b5e96b8f25222e0a7489d5497866e0d0c60a54958cba4a8297ec6c525f9522e2b2948a9413163c3258a08a92320543fa948b81e204d2a1fd27302714fae9f581e0a85718b4a155409a8124614a1f8f5aa813502414e82a922e1513e23389dca89318b4222942b82ea07f2a13c291222d508e035806f0641502679c82911e894ff633e86830e214fb600a802703214fa63688712a7c702d40fd53c785560abc14a91bea6bf4d7c40e4f1d8ed2069478e53878db6521a9bcc4671b1e207c3fa8e20a6df15c44ee4e2181de38829b3c4e31ef94d7e40481de9b4f01b46d35353866e09e47a25351844a01cc944534388a6061c06c8206a67f024c3ed8043040d4cce3078224a65344547f6830322614c767258d29055a34e2725cd251c960ac472d531180da06ea97ec6c70f694bee21882ea94e7114c12a82df072629ca97cc08904f23c820c5c6390315202e3fa880aa5c701ac9c352e1a5c20a9414c9100a5c33c841468f1ea5af4b5c14d82991e594b5e88e82b11e414b561c6843ca59b213440752b5a7be4de2959c2a722014a9e13c83f31e8d49f61b7877b07b946b637f87b29fdf01b40e048019002338c201880119c6114c7f7847109313fbe4008ce3013a3fbc6058cd308ce20046718453065a0d5464188671d0e4b746844e8781da05f43828e87103d26d613589b49fff5114a3387ae9fdf2004671845327153a4e00881c09c9b0c9c19086d100de4f3a400c485100138b642688049c2312047084e098ef6499a6ebc19b04510c166eb8417060a0c1c07587a71c9a08a26ebc3b3076a066c3d3822901d60c326e9c19b044936fe3289330900715ac09b480186a6200213fc36f1d2623c43d0827e9003200424f8b590f3e0ffc40184811cda))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c9f954398c4a337a440d3251102197c9928a5b048629c2440c881046229629e3c455030e01341034f47a78e50e414b82ad1e8d50e69e38f4d05263da29d6c0d1005140261b89008830b06142dc41238d564eb208ecfed023a048c79554358c52189c5d8542d8c4e2b3a9bcd3792209509e6bf848309ba0892a06ccbb0eea33823e0c7f71a551db63e0876d0f822bdc1218b628f83093c3e0476d846e1db293fc6a909813e76214841f0741047e222844316e9044e7ce811f1f5a044c795411f8232047c76f51b780e24dba8c6c81904313e767fa8f9d02523ba27f6cfed24fe44aa6c3c38f1b0d45d63cf836f22e945e68bc91b7231a0a441549498a36f45e4158829b2931463679d829d22e545e68bc918d051a0a94a4c518da37e0a3c7b45179a31a45e414c8f409a67197c699819914f2090c5324f45a81a46cc8db82b11e895036a068f5b05363d4aa06c29d0532476a9e2c67b0b3d2a76146910295272a4c54e534f88aa07a470bd2b11c2e10f2608c2fd05f2448254ed34f18220d0c54e4a93869a2a4a298c0d50a610ed622e83b4a7031194a1a537f8cbe4dd49bf8237049e2a229bfca5b047a2992549c33506822a4a9bbc63f0b8136a600b8da8a69f0cdc1978a94a56b18e468e50a1a9f24f643ba500f8c96069c10e4fe3883e1ec265ec0b90dde32f27f0c477089e514a5a3c32f168d3c2e0f58b3d0451397641982ce9c3711a41a284470f3254f26dfc35b25a5364e178804f28710c461158dbf103e210c382833904f2364c1884db5868a1c14a064b4785720c1a57fc265068a416a41cd39f0a7520c60028150905f2f141158b0c861b0dac1158173105e0c44147830c905f0dac224822b02e636fca788386862311bc11581a106210c769e292768623536c6df430586d654ea0bfc17f063a4ddc5a3417f860a05fc228847728ea05fc23b830508a2126c72e817f08ee0c14228831d03d20444188883906aa49e457f8db51ffe15c42c4900f105e09e44184839822205fc18281e9063a114423b8e5d06223a3c0888329037e29cc70d883926fe09947f1811b01363c2a70dcfe11c364282747d39f27c2081a188c79f02163a3c188934f27021eba72ec4011cb9386e95a82651c35333e34f86a70f2d29ce5398ccea56b03bc5ec50018c72083272ec17f060a114496e4105aa4e04143454c058996408259ec3d308792bfe088810b1b6a044493c952894e7301457f431d82fe120c1948e090f3e0c1432e8a7324ee0d44112935103d204443a6938f02d2058c59e8455063a10f494c8e5c967b2cf42028f53224a41940e88b5894e705fc0888a7320011d362418e09065207021e9c3d30e992d9622e949c94e705fc93380e90d9a120c32e830503d20444228938b20064d44a8793c516ca29cc95a53c5a4ce11449c584830cba08941e79351200603a40f4879f0e9a10f405393c5040e0ca49814305860a2d1a3c5c78b268136960078da4a82b11dca8a53e5801e0034083538fa84e3fba9b7c04501251f7636293e4820b1f740118104a003543c1b24b478222026c5a3858b0ae23caa743c06d0379382e1bd843c99ff119c1f5836b288d2f9607790008e9b05a43a6837a97a30dac233944696cb543c1b0486da9d220520bfc17f1a11193632680f12a7120162248804906b35dc9c79518900b18b4a0a431983c607945b6417f893e05fc18c941d10da320c19f8835283a320c38283e708ea10046698867100a2d945ac480599a60dac4024b6588da4dec681865b044a4a240cd80eb07662d94184486d82fe0c64227849908ea20d218cc17f063220d241ccbd904662c9a41acb590466302a418cbd104662c62417cbe504662cc218cc17f060a11449c58319100b100c6584319822205fc182845124ee0d846ad938b07ce11d42008a51149a2d645a38cd306d61c0c2b8937b1a06196c112928903660c6c70f8f8d11721622182cb59047e2eea168c4571c1505fe0bf8d08856b09941a8808907f20ad20bfc319196205fc24f42b388d2535a0bfc2d1089e0c1494a82b324ee302c669835107d62d645a38dbf061a207c0b781770fea382c67f8cf90c7215f40bf430585a20d5419682b319062d645a3870507f220146698e8710ce0dac23a937b24f2340c67c865b0afa4a2418280eb0fde04da402c46d05a2113c200938b18161944076936e82fb11b40be42b385a2113c5dd8805252a334c1f58351089e0c645ac8b4702e60c34605847505660aec2b8882f015e4abc17586ab04e601140278ef4905f50fca8d42b382e6334c23483eb06d611240f187991906219c382841d26f60adc681865b060a203c41781f9285a0aca402cbbb06a20b442278355190650cc3828e8719a6219c23a836b07d62d640b9937b1a06196c112830503362014a5b47d7a5ce5462168c7b9063232c4436849f06a2518c1688c44861b11a432881a103b10b4618c8b59168e0994a7082b5015e02dc9638cf883b3076410c42b5861a0b4441a883910621f5c15a873d291d0c363988737056a0c34a47486d863232c44368bbb188a527c669826506d60fac22494f290db0c640888ce3293e10045dd8b5902e60fe4436553d8e0a0ae420e551f841e2124a8f53478da64d1a71cc6111c7115de2bb8138aa770ae422387c8a4ef114493b55398e165462a9bc00f003e0652a9accf90dde) (ReplayFast.packedGroup 6 0x186412d81af1b2235f4352868b0d8e1b141f285e51b364f4c6cc41af85fa1e8c3d0825b075e084c0d782f90606396c73186a51d850ebe3d187a104b637dc352868b0d8a153c6ff41af85fa10bc21c83210c2608a457981af1cb6378c0e683ae835f10bc30982290c16109c1068b6105260ebc6b281af1bee07cc1c98db2875f1e7c217861304522f543d187a1086a186412d86a50d161b1c1f285e517922f3c2a783af26f50bf63058427041a10bc21c83210c2608a46c48e2f1b9a35747298def05f2084c5b08af303e6073414b8dab1ce62c2475142e9885e10d41f282e91bb2153c6b742e985d235e41498d8085d30ba47138e471c7e16fc1d682fd18a90ba62a782931d0506be71b82931cf501a674a84e11d65016637982f0800f001c9fb805880ab10e4213826d04e61aac178400780aa233c36d8e95050e174c016812d00123b1400386950b623b32016c8cf05d2342a004c61d0c1604b4ab3853c800f1b6c46780551d2a1ac40d68d65005a56243678ec900d23b143708d0b04b604c471b82590c2612ac30587a30c3a10ec9a38ed10ba61684143850b0d6a4cec1be82c517e616c46d98ecd0e8e1d5c46e88e5000e1f0c3e8808b0011001e46e88df0f861f9400380be80b3015469695890d9e35044678d390e4e34d4ac486cf1a82342c35888cf1a7210e42138069035a5364178405589561e8c21c861d0f4210ec309842f0c161e7c21a825b0942016434984f1035e04c49a3868b0d6a1b3c336805500f601dc03884d51a2e0f941958d0f1a4235146a083b10606096462a8c5b04f61c243b386de8cdb0164278825b035e04c4276866d0f421e8c255868b0d9e3504a6c8d21052e3492336c25b095604c421c861d086a186402291b704e24ecc9fa816d0052514405681410286175e72b82971c6506be02c84f10d5e1aac3378693094210bc21a91932756015403d807d00e2345c6908d3d1a86343c35c95971a821b8418181af1a8a1e341ed85d6835f09643a383b10cda06bc13d4059919e016469c93f780e24fea4e4c4390c3a10d430c8143029202b401493f5276605b2467c25b0d4a542a02cc4ef09423acc4e487930f1a3b3476886990e8e41846e880592b524fdc71b83b10d82565c467807725de56ac14a8e5aab5705142f5858a919f364471b8259087210bc3cf8ec906560c0c13d8c5b10521c2446755a98f1a10bc21a93bd07c927268308e7b085e10d44e495a7853238da2ebc7a10f3e175a4e4d3f713925002ad2d56f1bed568e3a08e5282631e8c3d084ab026156863cf87108dab176c36a553b8ba616cca9d559f8e821c9c73146d58f421e7c36a83d90f0121e63d187410e6a34d443c8d3cab1f014c21c8427213e52f417842e9ab12396c3678ec92b3e3594174958eab3f56243678ec91cb610e421380af05e201a43978eb2ab3b1c7c764559b8f123512a85c7a30f4212aca85559980960b7c09e93849a930c6c38b402f805a00bc6a44c718e0631c29a2c51326891b4e3d186d2ab2f1e8c489c79f122553663d1871d1a7a1b4e17094d88baf1b4c2eb8780ab2b13ac2788e8ca7a70ec42df93d2ab27348471784e51c554f4e17d8c5497e71ac49e948d58e82378a3b6c76d11aa2e7e5f9823504562e7a5f9cbf304822db2ac8d59109ce13b474655919d3e138c748558f8e463b12ac6d56f1bbd562e4e18ddeab131e8c3d0825b09521ac434555878e523aaaac2cea31d2a139469c5583802e1422ac0c06f26dd55fe1118a7aaafb199c2e6557b9b5236c2abcc6ef159d55de2288206871b0e340b25575a94a0aa414e9100aae705d46de942aaae3091420d54cf81e6533a708c79f1c2155be1128a7aaadb11dc3d8469b8cae11d4112426783424cc41f68e06807700ec34d8266a533114c94c82bf0e2955ae03693f4aad310cc21683daaacf0b7c685556585be1faaab1d105222e0a3c792556182fe2b52aafc48304495576a098714aab70a347a5555984ca0fe48be555786b20272aaac499286611dc3c0517ba2f63d0c7b5828d1e9d45eeaaa82a5053245eaaaad18f051e4702aa9c17915fd417e00c905e83f707ecaa8c8990cc5553e2a093d913b5553624087aeaa971b2426b4e0d81e63832aa4c075261554fe237821caa4f549c27884eb23c54d5e14193010cde4d5a93ec3ff24f94f8e31793e28dfb07a437e5539888a54fa9c5c2352a71403e233900e9a7f11449c54d37889e34fa2cec4491a6d0de61bc859caa8f10dc01886ed084a0bc220ec46508390bd603982f49933112c64c554588aa394475083a0aa870a8c14591ccaa8355044b48243127955061188237127126d635089b4aa7f112c616553d802e00340734c098c86191431f8c08a35b16cc8d6553b8b620e72a9cc46113b53fb603c93949ceb03b473a4ee9802e003406f41318dae1a2a08ecfed023a3ba40988ff4aa533d8c2718f64aa4f479c27291f0aa374854272921e8d671d7c13586b2aa2b3d6c7aa84e31ead53ce214841f073553c600f801101c553a62898faca9c3059c0c8549984b6526298ed4091b0e396c692829d1c45392e98e8e4aa6d311349b454d78c522a02440c65f110140262cb9008a96f022c0ef549f9e4644b414e9114a63b4c7415582af1cf53d167a38f44a93b11140ff549984be0bb2a29c04d0a79511e35086a507354f1e9e384c2a87f)) (q (ReplayFast.packedGroup 6 0x4663d1879f0252395c37d8eb70e3a3aec2da8e33053a0a6c08c4129855e0ab408ccd35093a39da048c02f03161a9417f86a500ba22bc01780070f461e8412d8eb702323aec35e86e102521a2c36386cb1d8238cc2f28d610fd60b7c72b82951a6a02442a78d8c8bcb096434b84a30ece21ac3e187470f1e3afa094c05d005e3adc08c8ebb115e1a940c5879f0252359c6b085130e0628d2094c05d005e3adc08c8ebb0e46395a08cc7a30d8a568202ec7a30f3e0174a65805d005e062c36a81291d8a046439d8e5a82331e7c6a481188253017409485e5005e062c36a87331c760a7469e887f0d2904a6017818b0daa017421c84270f3e1f7c09480af05e219b402292bb04e119b6399866c8fbf1e8c21c842f0f3e1c4438b86d1064104a646d81290fbe388c15780911a411f7e14e829701223492094cd55052e354208cc5471b210246035813b26dd01762a2802f115e062c36a8ed511ba3b2402e873b1cc5017635286d51daa143434b80071ace35ac01c876710de21d43f287df0232350402e81290122151c6cc84d91c7e0a647418b091b6e07446ff41198d4a359c6b5861d0c26182c30c93b5058a21fc6cb8119013e02fa46ec545005e062c36a87331da91f3e1be87ce915f00bc0c587a311ba3a5435288af11ba3a540178e910f461e7c39094cb1d391bee3d186ab05c21bea46ec02f1d2215142a38e9d1b0a236c715829d052e34b4727887f808a21fa457c6f31d311f9e39a8e568fa354ac75b476780724d1236ac7a32a551a562a38d948cdb34f41578e5e805f1a543f387530ece19b401788af0f2e001c309842f05620a6c15687d12ade1b549db8d208fa3346c3e88dde915f10bc00386131d12379cab786d5276e389c14e8d288fcf1d9c336802f1cf63b443848d390fce1b54ad347fd915e198a3f3c0070c2610bcad24709800e184c21787088d2b19b401786951d9a1e1476846958ece1a543b3866d0fce1e1474447e7800e184c21782b105360ab43f38d21276e56323f3c7d10f0a35123e8c0070c2610bc9db95812ade05346f146959d0a0ac414d82ad1a86390c34a8e668ecf19b4017878d1da21cc439f80570da639aa384d3b72b491b7e12686628d2b0534ac0466d800e109c3cf8cf30f721edc66b8cf10bd650cc6778769198917963d1879f0b6b0c5c9f444d59a7a1b4c69242fd809e40ca097ce7f056234f2060c7251d8900be01780c1025e0bf435286bf000e10e421788ef064631bc3cf8705159602245a5412f805e1a9435f80c1000e096c6ff812f1cc60bf626a8586825f1e8c3d0812f12420a5434586cb1c7d030635286bf005e03040a293170d960bf41d7ce63052a38fa17ec4390182051435286bf085e4c5c3658323005e001c3cf83af0e0e0bf21d7cde32a920a546ef42fd94f603fc63840c18c261a9435f842f000e0bf2017c6a5000e184c217802f0d7e03040a182fd938637fc2a78d728183026c01740698872109c17e402fab361a94003879f19e61afc3d38d40800f01a401786a501821afc0038d4105fe1c7c69e42ff8f461bca003c0c1050e001c01786a50d7e1e8c2728e9d0de61c7c74c42ab855613a42728e90855734d42708d2c800f00bc35282ff00d203041438007005e1a9469886bf1d56564c15586d30e3e3a9a155c2951ca5030601782ab2676174ca0180c0855700bc352800709aa1afc1558eab0e5a394a155c02f0d4a1afc26a80690f2a0ebc2728e4f055639ba29bcdef1a3613946f544d58c3a182c36995650a7d0ebe6a0872d1a49062e30e860b0a72187c29b40c1884e10d43b08910805f062c03480072b0a34e47518d0b26760a1c2e984e9058a0df428585a11d66427c2d98d651b6600bc000cdf7024a07cc0e880c100021ff43f3418b800e01a40d785d30bda062a0d7d5951a62138c696418b8316001c034858b035d0ba699288811ab229aa0ccc4270c2610bc305825b0332082c93c820d1172032c7478271030219d4014935126fe4dd45358abd046a2a320ccc1991a6629ac55e824114fd06be9a68d3509d63a7a0c5c00700d24d34309842f035e13ac2718d2d1a6a342c99d82870ba60ba42c1818b028a0d6c68d92890ed906be0038069269a184c2178d311d3e13c47468d0b26760a1c2e982e90b06062c0a2835b25121db46f74069800e10e42138045035e1d64136933b04e61aac0348ea32b22026c17ec149029a0bc2034c1af267601143ac800700d20bf42da805485fb001c0d7933b008a1d649908068835f4fec0358007035e0bf41d7800900d21a9435f84d509c236342a78eba89ab36142a78e9c801300241434069ab2201a21d7c1af000e0ebc35286b12b223a8a1d7c00705fa1f8475381af1d3e011430e860b04e20b7c29e82872b223a8c35f87211d550bf600393fb035e10bc21c806b00de0c843cf871705fa3a7c6c4854b1d550bf6217843906421e7c38b82fd1b1a15146cc42fd8f3e1c5c2a785471d7506be9fd806b00da01bc0038439084e026c0a4814d05fa06bc27183af1a1600cc17843af9c560a5c72742e9ab1e342a0d7c00727f601ac037806d013605240a682fd085e10e4190801d0f461e84309861904b606bc6e88dc30d4a1a2c36386c50bca1e5417441af85fa1e8c3d0825b035e38dc6bc86a50d161b142a78e3e835f0bf4217843906421e8c3d08613086a) (q (ReplayFast.packedGroup 6 0x1f7e2728f2c8fa33c9489a84e5226d1f3e1b783fd07391f0e1b783fd08e20f6a3d1c6d51352090449e47a188ea51d23b3c40315651d56512817512a91c76a8c8893101d1c4e97095628e1311f493e41fb848605d40fd46fb848e198a36bc9590482260a36ac6d5129a08ac4bb46d5846a08bc49c46d38cea00540d4939904e51b1e4c682451425049e961887b024e343235ec1e90c6a046235cd26524b6151c8184697a4f21bd234ad55d01d11a4e4df80ed13c519b607789ae8c3b007400a80988c0b11d49ac45e5a3e646041668fc68baf245c07789988b6b11cc9a545b1a3ae123489b4511863e042226ac1a1034a26ca24eca510f6e295a1e2d4f326110ebe51e84b314610cae29782e701c50bfe23f928885f715148b642298c66524a0ccc1e912f1062e2789366826311fc112412f9026228c2d3412d889a126a094c5112295048e40b860482331e7c32a92a080d30f143aa405d80de4fd202ac5a31a460e0c438404baa4e545201ac45116f100be2a38ffc805b0a8c00482a723b10026912829f23f5001e37187130de50006003933b084e10d4a9d802d000e1ac425487a30f4200249ad8001005e3aec38e8eb70e5204b472b402f8002001c00487a309521e84358935b00a652f401787311da900be3928001800e562400486cb005a342c000958f1d65002601680071a160024ac7802f0f2a3aca017c02d000e342c004958f0bad0026003812d0f2a0004004802f264253aa017c0070f2a0004096802f0f2a1cc400040098012001a000c0072676342cab386b105fa0df41628db31aca1c2401a82870ba634e428585a1000100b60038d0b00a6157401682870012026404d806b01ae054a016c055000e012c034805d0232233c016812d1d89046600395891d4e3a8c09686cb025e394a02ec0070096015402e8ea7025a568a02ec55d000e002402e4069800e012c02a95891a7a34c409688cf0d9e567c69c405d800e5624367959e8097157400380090f46001c25487a10d62012c9ad95890d96567c034404b800e5624358804b1a4a21e43978d390d8a3502025c05d0e821cbc1d780072b121b14025405d800e562499d805d0232396a02ec6c500b904660408439087610bc72582af263901a62a28ec880ab1574003800900aa1ccc0164055800e157400480550e76394c02ec5451cc5015600385d30bda001cac486c5084e174c2d8933b086a1874376855d050e46b41ce8d0b0c1614f406b80090806066446a8df680970a5471b402f853a38ea003c02f000e233c02a8e53009615740c5873b0daa3a9a02ac007005e233c025855d03161e8c3cf86fb1d4e1c840944007809600bc0038ea300d21ccc753400780aa001c02e80690f46244c76a4069809615740c586d480bb1c9c025400780aa12ac025855d0316001c3d184390f4210bc12d8ec51d2a187c35586fb1aca04c43458e5b0a1e38dc3678ec906460bec6334055800e015402e8ec90c2610bc90789c31bed0176399804a80ab1c84025c02f00960154376812305fe01a47518d3900ba1c8c11440698d4a233c69893b50d7e01a408c8eaa85ff048c0258055005e001c3d187a10c16186412d82ff1d1a3a8c25086970d4a0cac58487931b5616e47568d230b4621ac24e8a3d0d15127635a86c50d8e1b2c7558eaf1c5e1b843a382590f850cae01793171ce61b2c14c8e2e85ff012c02a88cf0246565cace4229800e184c21791b70bc2050c4e18dfe8247012c39880548233011437f80070872184c21795811d16025c7178d89065601b41818a9f045203bc5e6405d800e184c21791b70122017202ac02f00aa3a3475386d31ca60464751958705fe34c409182c50c3e357401c81191d461b4c72980070daa142c090886f0fca52e46c488db052e38ba17fc1191d461b4c72987a30f3e1ca475588e3025f0a5471741198da61aac08c4129a9963aaa08cce530d7e1cb4755405584b612ac46780551d8a1aac36981311cb638dc14a8d39008a01c44e491b680ab015436980911a7a001c097829d1c761b5c79f8613085e55bc6fd4091829a46da02ad3bd000e184c21780551c460a7426a91b700bb050c4e18de280ab001c309842f052e0abc69091b70286562a025c7a303161f440178e9f119e3acc17f80551cee00bc74f88cf00963aca02ac02f1d3e233c75980551c6601f438e8ebb11e61f9a02ac02f1d3e015475f8e9100ba233c759879f0e3a16d202ec8cf1d661ae412c8693094212ac00387a30c3a1e8421d86130c16096c9a382fd0d163b046d786cf0e8e348c93d8eba80ab00bc74f88cf1d6612ac3d187a104b61abc34586cf05fd012e15682b10536395c69a88d71c6500be017818b115e01740488eb302323afc02a8eb7025212746b0804b04e21f9c3cf95991b1a153c2dad2bb1d751276017818b115e01740488eb302323afc02a81291d6e1e8c3cf849d27c20e4c73b829b055a38cc72b871d0b6a3aea24ec5131d7e182c30c8daf0b72168c67a4055800e187c35586fb1cae0abc15682971a6a39dc7198045105a0bf402a8ec10f9e36ba094c02f00ba02447598eb702520bfe38e8eba825301740178eb701223acc0948d6105be1f9a094c05d005e3adc16288af01223acc34980070f4610e4213879f015e00e4289876705e221bc2da87e51c660a7469a887f1b1a027c05f81151be5) (ReplayFast.packedGroup 6 0x14742eb893313c61a4c38384ae8baf007401181091a221c0c257890f0bad12be02c84ad095e365c33287372051243e07980f1121d030649781e9003a008c49c80c102121c0c02c8ed5254219944a640c1925e4f540f48059002a008c239941d1f36038c11487950cca4a840608ed49273016428e8a56925f11449ea892f029619a430994331271253602c84ab0e061ae249cc451283e0074013801500460a1433a93d51ace051c33e8a9f0dba12448bc492f88a2507c0f4801d002a008c93b92d3021e10bc950866501320552493c7950139246e00e8015012e45e2484c5ed0329241e23d822491ab0a8414582a31e9921e625584a90bd617b44bc898312fe12cc265855f2465206600e802b2542109c21c800105d51d569f684ab12fa28a450a87550996413a3c8d17322fa0a5479d46d5a3660a448ed46d38c9e1f5c88546bd92120904483466d8fae363a17fc2792145049e6d6938a823303fc17f41158a1e14347d84059a7fa249c02c855d27fa1af408a81190ac625f208ac115045104669fe805902321af425584a9024e15d42f6875527da4134270904e824f01642b18a14823301649fe8027003a25cc32a89130aba045411486bd024e04644be41278aba08a40938119135d049e2ae82290456255408cc57514f5045634186750dda1bcc3198031023101669fe81150da6016449386bd0cd90166093805927fa005425684a9004625cc35e881901be039c2c185b68da723549fe412780b2049a08ad3fd022a249a093c6830cea1bd208ac115024e1e4436993fd00b21a0c33a8027002a12a401181910dea1b54319866701ce1e8c7ea9093247a20640f9897d12fe12cc53d46d58d064ff432a879f0da904563c886d300b24ff465c8115124e206634186750dea1e7c32a88190c66199c3d1915c90331a0c33a86f5095a12a443c41158d0619d437a8cb90f3e009c00a84ad095206440168a510caa206408a8879a54214fc3d18002822b1a0c33a86f51972007401186330cce1e8c7ea9093020e07cc813811512112066013801d0e9a1a6a3d1c9d30dde28c23c8d3fd005a17b452846d58cfa4a8438a8425283d1b4e36993fc80b34ff402c86d38d7a249a093d3fd0d0619f440c4059a7fa249c02c93fd0d0619f4255801d09523f8438a848105760d5ca0981270cce0464212802b0062052409f86ed06420bb450f88ef0e72012a093c6830cea19b46f88127023218cc379466d8daa1e8c4b44127a2561ce48ae40e1923608fc4a6405980b224249fe86830cfa1c5424084ab004e007400a887914a2195462b832912ea260c49c81c112f2025404581a509963c4a02cd3fd124e049c3c886830cea1bcc9fe867d0e2a008c00a80e100b224bc08c86670da60c6ca87866d045a09144d4466d8952248c3368ff4824f1e44011801501c224bc00e8097024d25ce49393fc80b30aec3418675089e0d5402c4879805a4ff23c8c92f0d0619f438a93fd10f2091c5288633023210944ab879090f321e49fe4959889e255e1aa942490f300740168a510c66046443c92c31ce226ea491d14729d24572490c01d002a02544908a1f0afe062a490c921124615d40c548e5895612a447241af835e56124a5c44b1979251673e821a927b1bbc6a545b586aa16d224ac4510929249e528802d805a2356241865d004e00744c648198e2a1e2e07f900289ab18a446a402d948e249c23b878b06b204b4493878b06b202743cf892708ee009c00e8329037a297c54f8015031e1e2c1ac8ab30cfa0f9c9e7802d09aa24f44ac894b12ae2514850893889ab190440c84d513fe26944fe89e703461124ab9481992d225d44b9826712fd135626a86410c5227144cf93310ada20624e2c17306d6212c81c828b206d1e2e23b8767124e11dc1948027003a06f452f879f15661a0c33e87150f5e25843d9861525be008c0878675002a1a1c1bd8273159627143c5809c938b113c24980150cea09cc3c492d726f2053400283f313892b2e3418023093610f41ad82c2953f1a0c013868700462a7a559c683004e1a1c0119541153f07a422892d3283e12641ad840314ff0b0c70549278cbe162c4934a5f88ee1dec20083df084229fa493c9bb00460074083892701de15b452f8ff4938b279c13289c4924f15b43de89bb14be009c00e8907123611dc19481bd124e068c8564a8d91321bea53fc6830cfa1dec9d28401252a4d8c1f04a5f94be24f4126890e94bf08ec11b8906948f1ef45094a3d88ce28d60d38a08831712ac254818b290e138c2758f72944b1e2493349c9895612a48a8914709ca3caa4dfc61511e126ce0778c04831712ac2549233031649324ccc3f1214d26363a68224922f50ac0ba93ea875f12ac2548a47143e132c1d7914492271d34aaf4911899615423e0c7c1118521e60f5887891cb528c68c48d584862352016c027002a12a425784030f261e340c7802c91c71bfc2a848df89060ca2016c5b90c0e55b2004c02d00111dc631482470ee12376147806484cf05dc13348d58cc622642ce48199032198a467c47d08021deca849294915f11acaa7487f87e609941b5884a90f709e48e848798f3e525243ac18f0b711f9e3f3951b1ed121c613c911e90d7158ca2d47a1889a1e82416c78f0f263da23e7c44d0f9d205e31d94708fd70dbc23e8a5e8fcf54a427584f12421)))) (q (q (ReplayFast.packedGroup 6 0xb341659102926b2ae449a495188e21144958493582222bc41a18adb15e224d455948dd91ba446a49ac0b70222004c00d8093164a11c424989350112346c68c92b0926b02bc49a92c712a12c96088836695e30444009801b15e22acc049893f0112346c68c836708e2124c9584af182220d4456dc25d222a096c881828f01363c8a565c25d04b6441488b828b22492ae608880130036096c12e809725c12a7612e825b153a4452559c11104ba004c00d825b012e558a49ac935016624fa54fc36b2a450dde1f48bd0864f11e415d832703d2115c21e837506ee030406480d90051297e2b193e694af11041a783f5091d29463d19002948f55e454d4a3186a204e2514ca291e2a435c0ea9040945328a477e81cf20e928a60e481c71ecd02f619380bd0641287e19394df0f45285e28b85ff0b4d285632b8968942711fc8d4471d8e3a106a504c4cb0ab127fe23f80ff04411c3e3bb870f2a9927f623f89a893cf03cc81849e381ee00524e4c4510c6a4f344e4820a93a74a249a886f693931a6c4c18d1081830aec19092af01820baa4e2c4cb0b8526ee32a956c935f195c43449a98cae46a400a8224934b08d4230899f9c0e08624c8c1a31411263632a8716875b0eb41d491b8875743441d590be895b0dfc256451180ea14424c1c0a3009200524bfd28912fb107c10649798ef62b6a4bbc07725dd25d629d83c900c925ce3cf8483254525be2c7863f0b8525a631985830cd12586322918d0cc52556368831700d20a0a4a7c6e5014a142200ac015251500d600a8034929b0054aa24939802a3a82499c0151c2d24be00a934e91f3005472848a3802a534a446c0151af51d7600a875c905f00546304819802a34523d1c0151c3d1d5600a8e1084ff005413f46f7802a2de205ec015017906de00a81b68daf005496c46c7802a514217ac01505e91af600a936a8d1700543454029802a00a234ec6590ef21eb234bc1431d151a0e1ff93088ceb512c29e84c28baf4a4c59b8ab9047e2e5a2a5c047098514de65386ef183d1316021806d02c607042f38194895b072458f8af5034e2c92016c02d105e2dca255c7070e063202254c70718e10ebe0218aea862b059c9518285883e082a0d7c47729b9066600a80c72759038e00a80cd2521038607090a71e4a071c82540e1a0763bdc0e28f0e8183005435580bc80b300449d7403fa93e00fc7968295223900fe15782971e4100b60168b5f04862bc2016c231046e2b72013c2570d3a00fca2b40238576016200ec8a3111900560608015148e294200ac02d018212ac01380150952007426285d70cce19942a592a1086a109c00085ed143e06bc3c787950736065410580230d8e1af2011c02d0182007426285d70cce19949508427002a009c2f684ab0a9612a450f81af0f1e10d400087950736065410580e112ed0076016801d002a008c3058613012a14dc50f4023805a007400a802301c618c431986670c6a17ac50f80950eaa157c4e44023805a007401186650cae041c14240e3805a4a840f4854b0bda14dc0718a17033223e44a742ab85760d5c193405988fe501a016c059005908a632d811880b317ac2f6831500b218cc34b896104820eba02cc4ad01c60c5450f8059045203a432b941303d617ac25586f725421b5c21791a9099636ac75582ab1aba07cc4c8870b12dd12b6114865703d6287c2f68027002a18d446492a1085e46a4155c13f02760aaa18ac0c1142508a60608a13045226ec11a89608453287c2f585ed125e1bdc33286830cea12b425483af062a08a237bc6830cea007429b8669029205342c1802b10324a8437b87a31bf524be31983ae924319543d643158a72035c37a42ab895612a41554285850a016418a491b8c16184c334490f88fa1eca36ac0eb0da923d62df912891cb181c6d8487986a2022409b467d88e219f23bfc3fd26111b5660893288d27034c17542d585aa198a343c44b285519f61fe877e8c3b11bc4ed454b803a005404a454591ea151414f82a3051646fa2a2c6d5051a529a24ec4770f5d12461a2920a862b152c8af854f1fe90a1602c854b0a8a151c7fd418b848650aa060c0c1005b2944016849c8183030430e86670c66183430580270d0e0a14201879508020dec0c583151241062e25584a9143e062c3a1804a862b1244249835915950a16060861d0cfa19d4013801d002a008c04e869308ea12642278271062a504c14286dd22f10c5668884750cfa19d400e802326e60c5436e891a8d2719f433a86dd0d251a5e33386350c6621e44be46938bd6009c00e81bd0d26030404e86670c66016428e867d0d0e1e5c3c0955508e210841ed931506b22482349c0c1013a18d407186670c6618c433a80150d0e1d8c3c7844d093210a4a6a835b1241152e02c84ab22a23fcc2a5915685570aac74f8d3109de3a32060c027003a17ac2eb8665018207ac34d92a10382109ca1940c18bae199430e85eb0182009c00e81bd143e14dc34992a11b3a2582349c4ab095210bc21381af0f2a126229bc4ab095214dc47292a08baf187433e8675143e1b742b4818a895f035c29c40c18182038e01380150bda0642060c6830cea030434b86f2818324bc9ea81e90956007400a84a900460304239941d1f36038c11487950132199495081af143d0306060892f004600740848d1100b2) (ReplayFast.packedGroup 6 0x23b617d912311da3cd415082a922cd0bee15091672556014c60891330542459c14e8f3510e602649908ffd00e20bea017c02f22c131c69de912298b71ccc8b04c1185421cfc8b342a185423ff435186bf040a45b42a79158980b153c8b642fba2b2151c8b042a1854201ac03a8f352246301488982952266003460842a18542444c0298c1122664bd48ac8c5b22da0bec8b094bd18c31c8c02b4c5b8d461afa608c03723a6015c38f916c8543301489184d9226623b41508f34980b0a2c8998c05051e3cd2602c06b02824b2a5f9c79522852f463c7916e979f00349774b65814a148c8bb497d84460884303897c95ff004400681c09597011443b416d87960efc0b64ab9889e507a363c1ed0d8e551a004c00900c91a5634a84de92e719744b94ab380024d5254ec333299d28063228a00947f0904a24477f88e21dfa3f5c3ff0fd50e16222957080770e1401d494f8ca254fa412c001104914a6294894e882f4d4470e431188ca0c42208c411082d0ef623283bc874f10241d34a379b523a4a516c44116c90956000825484ff0ffc13f4a1b88da4a3a500c23b1a9d27ee00092f693eb1974a1349f19abe4f1a4dac69f136927be0008d8693db100495b49eb88ee0ca24f1d3c913c6400a4e6c25f04c21e7c23b843c92cb120421e469388ae1a4a361c6590d85134e2698247047625924d0c4490835265e2cf93ee92b716a48c1493581e61c1c2b1902889932934264865315961b0e3bc8ada8d2b195434a8fe30d851a56009802504b617b40c886948d8724d4009802504c2096c2f687930d850e861d0879307311a563c68785073d132656589890d0a19fc264822f048a26dc34a892a899312142648a431596262412e895b08a60eb44db89971342203c94287750e12280a4d0ca2d0c5e1114342867704be096c0ff80af1539265e565895b08a60eb44db846114862624222825f04b6265c06b82f305d61bb4196803122ea280c75c8774932f2b2c4ad8453075a26dc2308a431312111412f801b004a24ac1a9895d037a4e2c0d192851b7221848ba848f07e2280a4c9c707108d256e4ae8acb139e0d245218989003600944bc81c11406256c0d290a492b725e450183f108ba273c2228485065a123c64c8861145a4a149c589b701d207dc50a9506928f195c112493f95723ec45598fa305923e9a38dc64526610eb60f583ac8dab1e3493343ad8f3e120c9584305a8420c121d5c6d5075a0eac86243ad87620eb48d946d5a3c20eb4868430592b611d41828473132e264c4cd84710daa2682182c95b08ee0c1452946d584ba096c197827904ca45c2182c95b08e6277c36a879903ca256c238845b1406273c18289f08dab256c22d8651127e206c10d847308ee1a1433f825d0e361b5249fc9cd0f3224fa4a0c70b01e62aa249fc95b08e2116c26f894103ca251c182893e9283137c4f78237128127364ad847108b6137c4f5493f939a08dc49f4947940208dc4a349eb907e1edc4e68db514012796322823b1ce9256e04e849b089a114412e825b09be1e544ad9340930b1bbc516497184f243024b5c2971e81256e4ad89e512e1256e4b580250026063c12d89eb12b626140b98afe92d725ac4e68243127d27ae4ae8243131127964f782431281244e8c791dd058e3f323c8c7911ea60a3c8d949098cfe19dc36e44df92ba004c00d8099121217b40098025032a17ac26f87950f12244c81d80e1039a25460e98eee89bf006c33f84c9121219dc2f68013004a06549f985eb09be097412d89eb03821a6c53d808f22f21e344dd89fb12a227944fa8f1d13d927ee4fd8a3f1e3a28da4f5c4c904ba096c200917892131324009802513d618d44848e1293d717b44ae80250026063c33b86890ec6286c33b80130036023c04c93f313d52a7637982f29227097400d802504c206f4a6081c089932f3c489892b17a217b42644a398e06415a264cbcf004a004c0c78913125628e42648a1515392f4600980250bda065440b84c9945a27c44ae86770026132451c8177209a12cc50d4bcf92261a1400980250d1200844ae8bcf03d218d450782350bda17ac0ca859f0416109c49589b7102e195c9f74bcf92ba283c1208988979b109c10549eb84b63c9c77893a11e66168c4f54bc9844a11fc0844913922604445e48655172d2f2631a85eb03d2004c01286890bda19a40ca88c90b3e082c2138457263e188256dc6850cfe2b6a489c11104ba004c00d825b01262e5c4bc8913080a4dc438949138036009432b891295b71ec456d87ac972f2b2c5074b798db63e525b9d575294a4474147910c96bf118411c8d8e966f03bc7344b258ed22a7a56dc4810e292a764ae898913e253e44079285141e2a744bc8acb8f72294a54ec9b71c8a280a4e3c68500421994a2a49a58c96068c4d24951811e05dc1fc8efb1df23bdc27187951dfd0c361fc830c926b004c012826104b60e6c1cc876103210f6e088893507b6254420089c7069a2b6a4a8c01300422cdc06f8a9d1bce2b2c4a88366953b097400d825b0fb64b824a8c1e912a10f6e592893502220974009826104b600841a18b3701be07a454e836708e211441ed92b115d64b846f34a9d953a2b2a59bc25d04b63e8c7d2828d1f512c96088840106862b6e1b38ada821b0cc40864af19fd60b347fc4ab99566443c163912e9567)) (q (ReplayFast.packedGroup 6 0x146632587e9264e4e2a28ac9b9126a12844c58a1d0c6a15d441d85150c5628ec44889d10dde14643dc80af016e2954104892d0906062434548918cae115c4a68544907724d44c586351372195c2858a1d0aea224441d888912ba27443778443130625fc0758893094612943dc85551ada29524c1c9d10df21284057945f13c2504c5098587270a013491e495d8c6a115c47580c90416036433f894d89061ee452a4515943a15d425084a50a2a145c37780af11d6274249ac9350482257a49ac935129925565e784c2929b1ee42f68a411146258a49ac5631372120c32a87b30f621b3428584a32512483c8a88587282605149ef91290e724552495c4a3094a193c48489e1090251ec19486ff148a15449738774921303cc10d48e38faa238ca3d48f9834a28b2476c63508ae23ac344820a91471284253812f8c5a05d40978a3e911b1d7445485c290ef22842d34873937a137c4c7482f8cae18d4334421b8946129432792e90435209e3ea8550904b15f428b4819894e128c3b485ca9017192c3f488b110464e2c45081e50942129c3ae8415147628444ed85a7045605bca0d898a8fd3129c25181a30b851f8604483f903c10f361e683170f691e8e04481df101604e23c2c0b51cea03b419f8e7c8f0715049668a9e8ebb129425387fa8def44d489d84e3226d1bd603b88d2875b038c85c80ac825304a41d646d78cae0c4c112452b8a5649fa18ac1e9062a1882363c025031e065406490008d87115c10646978d2e1b0c572817916851b0e0b98177174d1a5e5c28b2302ea326a34ac13b0fb5004e00986c68d17004c4f146898026260a342c01313f919fe00989a8864f004c1934677802629422a2c01313a5137e00989c881c7004c07141998026066200ac013002900d600980348757004c4a64335802623e2189c01311450c16009888c85eb004c3ae42af802620ba13fc0131031098600987a284bf004c13f425d80261bda12dc013138106de00981b68377004c36b409780260bd2014c0130d15009600980288043120423e82828037181c1124013812e004c182844f29321bb401889cd055d004e189802509be2e5c34a801304be006c010879f090224ba012c02503760cd44ef41bb804a0ce44eb4025972e1b0c521825b004a06ec1f3816f141e26dc4d2895c84b7025c12e825b12121512012c02527962e5a012c025003619da0ddc3130756006c01284df04c20ffc0dd86778e9a2e5a130c4df012e0974130825b0a8a0e641cf841f0f0648c45cb43ab8756096c12e80972812004c00d80988757025c12e87950f120f841d58a0289a7520c264c4c9239e0a3c7c944c985520a447a743db88aa14c21d4c23526610e3e15c9472812f025c157c67f0cee097400d826104b62e5c1c784df055e1b74226839927ea45e204bc0970d0a19fc33b801b04b600841ed835906b61c5437a851d265a03a44e786070c22185432c810f139a113424983a9029a051c002853d04ca27a44cd893513a90ea633b86850dea097412d83a90e250f6e01286890626195456d87790bda167c1ed879f012e199c34a81e9138d0f6e32a86690c6a1a521d6c1151f550e3e1c78a4c86270c4c52642ef85de081a094c923022a04a21d4d17b139e29344c289b7075208c4507946113110ea6526823d136d0c4e3de8a0e820b114c8ba4097812e283c082879f06261204009825f003600843de8a4d099224bc26f4313812e0d92083c785073504165cb8097812e29341c7809712561a1433f86770d1211dc083844f06aa27341d689df03d204144db84d301da0c4a083c92b012e29342c0832d0d0a19dc00d80210dea273c1d489b704760f6c5018467020e096c75880ef15e10ea60f589cd20061144075877113110e3e3db8a52812f19fc33b825d0026006c12d80970dba0abc8bc4389a3061882189cd711ae64ac2157c40309bd0a8620d9489187502463dd8ad880ab5114a3387ac807709a449c403787aa0f4421e402f805e3cd47028e030076459c15791330562450c14e91230552444c01b803d8e62015a01bc6ab05c200dc137800f001a0e3c1c4940f062619e41618069260100be02a91590076459c01e9113054600ba01ec03d11d90156638803d8076459c01e9113052e44cc3f0805700aa45640488c5a80ab00ec8b38297005f44cc04d8873029a00ba01ec03b0522459a01dc03b224600f48898795051a450a01ec7950fd23cd49db90b5075241640ad82a1229e00f434b9143039201545e843a98fd23cd49db90b5276a1a5c01d91231612450c1f0809b07522cbc1fd8293196a0d6c89946978fd23cd44129113008a1a5c97f91588d2f1fa479a88252226011435282a1229e13848b086bf0d2e2aca412c795228600ec14691228fd32fcc01d8299224500ee01d8f350d961e544aa9142807727ec82c86cb1c06209488988771f6a30147fe803b22c21fa489988d722da1c846b480568fd30cb40a9809a8077057402b932122660b34150914f0a2600f4a5c87e9104e1e3c01d916e980b1b2c26c88db226645b40ae8c6090ef010443b4ab3980a3ff24fdc79500ba3cd48a186cb12ab0a9498b911285f71ac417e42a18542459c17d914305620a9c14d8f35222623b6565912285f730448998e031c0a0bec89188ed2226014c3589313156627ec138915900ea0b5c7fe89551809) (q (ReplayFast.packedGroup 6 0x2b4a3fecad311461ff4603941d15a622cc228864516aa310c2c088a90fde4a14998943319a122cea0e8bb9188618a42c08ea89153523c6a980af258e33da451c23b049a2bf23fec7fd15a5224623b947490e71edc68347fd96aa301c63f86450b021ff242bc1a112c11ff6076846b01120cdc4ee475da8364f5431a81e90f3e195428e89bb27ae2d9448a8c4b0c41176e33e8fed0efd156e31a93cd0416012405144a788aa4f3431a8d57030e028c6e28a3710b9028e23d86d7014646a2252c64f0e0e03cc88592e714bd128e03c81c089430d54124c40326d100d618280e8803b1d7400e87b714a9007601a875d003a08c44dc875d006a0074124823110ae198493380e90dfe1d9448c8a44803b1d743db8a55003a12844f5832910ae116c240894312122762250c01d0bb600743ae856d094221cc01a875d0c52128c33187651182129424e44a1894e21cc01a875d0c52282c4d389430942198c4fb88c1274a129644984a4894f156c2ed44a3806a1d7431484a709461ff49bb48738c821d7242bc9eb11be269a40cc5172511202e18982208f9f032c06d80248b27196c2c9863903d2088c944897f036e10bc47040358eba1edc01a44a58dfe129201ac03514aa00742edca4513d6284200ec01d0f7a293a2cdc59b036606045d244a5894612942b685508a3325f428bc0fb01ee0092250c4a7094624121d6c8c30ade198a01ac03512bd086e10b847b0c72088494481b10c22038c1d687e8842f03ec3fc4035842e068c01a89670eba066c9e587b7131d00d63ae82170436145c0cd81a30069125609e9294806b128425189b908ea49dc11082250c0e384c962813d125a093451d803500ee16cc8a242178eba086c24a898b042e26e42d08a55147625246af87cf13e5125610d875d1316085c24a43a7874e0eda24ac4a3094e18fc2e188b110ae28443dd8a3b137229546af865d18ae499c4f995131409086628a9002842f128c253863f0b8622c4406882303ca146411b8219082a176c311898b046e0864235845b042e08dc0778a111c2605bc0ee83e7092a27841ac892c8fd306ec8d047cf8c9211a43b481a510320fb41b592c88a2b03ec28a454588a211d42a2475d803a293a10dc01d149e1edc10d475388ea006c70945a18f420c7210dc21b0b41156e07486ff24ce1d9425384a3094a191c2e088ad0faa17bc2ad45a194aa26e400e8a4f0c4a128425384a324ce1d949bb88a91142169c0bb89f30f42145e3de8a10877309e41dc421b803a129c25281e50a32192c0d187e911621f4c411821b0432105445986250c56261c5068a2b28c205fc494421b803a08dc527401d843617ac28b85a1003a29244c085a5937611dc345401d8b42145c4a1821b123e128c25285a5131e21cc31a93d51c261144057816f003a28cc298893101de25b40d18962803b128425384a5003916964a185a504351a2e3c68f9a8b43228c28b868b14aa192c48f862d0436168425384a313761d942e088a91016257a345c5171286086c34589430436247c25184a51a2224ec34d468b937a169628e894d1375145e10d891f0942129c3cc88a30c9224340f1862d124a227c34585171122169c2d2819b0ed205bc0bc87530d36268c3e7899c8d17243423788a30c921e6448f862d03c61d7440d868b124a227c0f884a1094e145c44885a70336069c3b28936921b228c3248943094612944a988ad0faa24324a9c8a30c92086c25384a30b821da44a4c98b28c628124a1c569143924de10d891f126e25240bc867d1285253637f8765123124ee0cd80eb12d9249625384a50f32192442c491f8bda28ea48cc4a709461294323855111961702448c4a70946224248ac6650c6a384c9ea81e90f3e14745b285ae8437086c508490d8e061542451c5eb14892236237868b8456276a28bc7990c92176a00ec62b0a2e00742d3413788ca068407681368bb7129c251888c8b97400c90789f48a2b03dc0dd88168437086c2ed868b0f7214542e5897b0bda228a2e5c6330b064f5c2f685cb131d228e4518a22920b069c3ba88e3a64e170a345c21b0a2a254c2c1863327ae1a2a2edc5db12bd1a2e3dc89628bb7241431a85db11c6516434549058bb620bc471c5150b061ee451945db8c6a145425184a50caa25e433489690bda17ac4fc855d1446289c0d2851912da17bc4d645cb9146290210dc21b123e24142b487b9126225e448c85db121a195c25384a3094a120c46f87b32462249437f87650c8e06942a888cb0b95176e22e891f0ad2128c2528235122a193c3dc83a91262207c32a88e289ef224c2a8421b8f7215c427b894d0caa315c2f585db037e086c11c824b1275086e22e895d043624ec4d8808b034a24d604d8f088bb7268c11c893489ef15c432b898309ee0d4c28a89790bb513de4b18a071442523423d8a490c8e13da4c1c3530a2a0e9452a85db8cae1284251879f0906400c9e580e924ce4d449078a2f0c6619a42ed84171b52147c1e091e292bb24d44d5494d929a08e44de44f7894e128c25284f71106224c45385531bae170a09bd4e5026d24564848914929b26f449ac461043524ae22b88eb0192082c06c8684843703bc10d48918eba49ba41dd3cb082e36a48bb44f78942128c04584f68d17257c5228519137114563dc856314aa14544af865518ae281423082351255) (ReplayFast.packedGroup 6 0x250a20cc50101e610624a1c7bd157d24de49b893b8f7a24ea49bc65f0f7a15bc2c5816511be520449b493b8f6e339249bc10b1fea03bc0788bca92634ec499b492d8c522e82495c92b0fbf24b427187de925b454c2788f28925745148a484eb1e4d06760ce8a7d14d205cc55549298f3e0aec4b2492588ae082a491d1c31ee60a64909491f8dce24660548508922b3d9c7a5829b1f1122ee00092d48ec719bc3b147518c1202b22ccc5990ea122de04a8aeb00d6088a459c7b715210ece13c83b2835f5114a3381ae906b093411d8b0084a329b411b8a8e82cb09440b2880193d6200a0b2c16504a208ec3ebc9eb0d7b1edc6074251a6fe05960f5865b291a1f5c22b927904a211fc15d9289044a04040db80d92686081c361804f0c160bcc21e910902c909463eb845704a211d440084990d7a0c74401c7b715b1200612884750fae115c12684990d7a0c743ecc7b716b91af632d8475044a06cc9a881eb26861af473292c52aee182c1c5425184a21f6412787bb11be29ba3ecc7b711be2b02128c251049a1edc46f8b40812302443ec47d78fae34ca3f9c7b717451f663db8ac08faf27ac3eb87d904861fc63db8a6e8fb31edc54147d7848e09343db8aee8f9b006400681948273075409c477381de25123aec0ef0c9e540c38187d68e970dd41f2471d8ee60c12169c0b70dde0b4a369c707272d1a063a5816b0b3d19b6044864d87f2077a301d39b209517c632080f10aff1c1c52f430b81de0c2a2b2c67323450dee1168ea4826b04d41bd44a78f9a22da1dec60324d50e9e88b889d227505f613c8309077a1bfc3b2849c82f74f64a44413785ae0b7421e41358cf61a0438a8d7e82672b4c099835306960cfc6708c43283a31fa099c17d19c219340998c0715a6024c1d38b54826705f46708ad301262d5409b8135026605ec0758a1282f704dc25387b91a0e25e46778cd110060fc422e817a894f11142218bb924f2310a0becad301262d5409b813502fa301c1d38d0708de1944677808b0afe37e21d3c0ef0c9e15c409b897919de3344045944e8617272c3ec8b3682fb2d5409b84df1a222ee40758571283a310c67789cb100617d42f887ef1126155c37f87030a3a341a09bc24b122a338209ac17d180e04d463f8b5501262b4c3dc81371a0d05f609a81330126195c31987b91a0e25e43cf848324ce03a466186e7082d04d66708ad3026a301c63f80ed08d62d54327857113ba022c677413792f233bc09b8cd0826b024c0998b5509be2002099cad3026633841a98b5515a604cc670824b19ee024c09a8c0708c205f463f864d0caa51ec37f80ef0c9e19b20bec135180e2d54569813319c2092c67b809302fa03b4230824b094e11f466883f1034208561d382150eca207c94289211086218437f830a894f1954076824b0f661bfc36943a788c20fc40d08215103e2074942884310a221841d3413596aa2b4c0998ce1049633dc09a8bb9070a02d440a87f50aee33ba09ac56508fe024c32b8b5515a604cc670824b19ee009c4178a13044a310c253855d01d6066c05b8caf026a0fdc3f98809296e33ba2b2cb5515a604cc670824b19ee31fc2b29491177115960998ce101261594326c7b91a0d159632b81eb0f3e120c80193cb11da36c473284a7001e007c05488fb0b5e0652099ccf716aa024c56989150c9a1c74603875d177202d431787f11a0e02d448a856501de022409947f18a3a1bfc39c80ef0c9e20d23aecad301262d5448a864d0eba0cdc63f471d95a6024c5aa89150c9a0cb423a849b089e0d0c621464d99ee024c56988b3180e193463f871d1a0e1d745dc80b50aca03bc451475d88e633dc5aa809315a611449ea941d093638a445d8c430df21bbc720471d8a3a1d7437f871d177119363f8817d9a0e05f440f87d50c991fc623b875d0fe22ee2459ccf701262b4c26f8d11177203ac31788b3283a52a462148b399ee024c26f8bb918fe22cc4a58c429167024c34d8d1108ea113c4598498922b08fc1198bb909be301a38ec0b501de1c742038eb08fe302d4a4580ed0c7b1fbc3f8863d0fee102c20d490d813645e245ac1c1146e058c47d47578eae4d8445a438d89021e7c15d82d101ba115c0f4838d05e619cc6e0804f04e50e360f4845701ba0b4421e838d05e5009e31a892a803b0074013400b803a002a45bc01d116d22d600e88b48f9b00743e647c5803a1f123b5c01d0ed5242622b855a8f971f2c0de48038116200a400c63315a6344434d87a1100201cc2f681090e2e12ac0c9800f20ae025434b808b1e611c76327871c825304a4491490582e605d465448018caa315c4dd851d1a221a6c0398da927ae0f043c6809c8aef022c2bb413390024efc09948a39cfa200209bc33f0466022c2bf81368ffb11542ad40938126228a3d1c465153d0c2e76b830a8127024c454468f86d64e02049c8a30ffa21cc0498ad316aa160412686410d1e32bc18e84d517711a3e0748e0919a211d4201812d1a7e42ec196831b1772310c0fb83f30166066c3d140938ffa21cc2d08c7f1c12334432e956d0eca2d545dc8093195e16741f6836b101e21349c040939c1222fc6688c7f15a62d542018089254e369c9c780930d1e07da470c629177122ce63f8b5515a61004668938f28ba4be23fecad302fe1ff4454c7bd19c11ff63fe88a382fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc223d1c1a50f45041615e81051b5105b60b680e293ff06940d18a86920b24145c38177176527f69e5900315fe025c10349fb8cf2372a1d9c465076527e69d38d1c93ef2ee42a08cae8c9b02244fa864d03c20fe4648464d811227d45f48c91034619321d9c3f3076527d60d289f28ea702d451841e183c2077c0b7819b0ea5272623a80d31a3a55dc303935126060892360c6c1139115166598c870a8a31222dec5bd0aa127a6121823716d5216607f94ad13fd16f62de8858847b1ef411e89e919b527ce04483f303bd27a611e89eb137b1edc67d423d8ada08f216ac7bd270508f64f4823d05aa11fc4de49e98cbe0b544f489ef91be127a4f4c9eb0cbe08f416a865b0232023437c8803049a3b4c4f049df98921eec61649bd86521f62459c34504ca461a16ac23d29021f6411e89bd05aa08dc126948111650b5611e94810d7a08f4a40865f093e277c2bd8645137a02344f082d51aa619143f792852662278e3db8cd485ab26f404689e1016e15ec31393dd065a0b544ce49e18f6e31224efc9bd1005276622b80d306ae4abc37984570576034c4a9469381f203f40124397950a0e5c34949bd937a08f4a40893a937b08f4239835925a626f24e4c359057615da360c0d30d8126f611e835908e627ac09689bd13b21edc2bc89c8937b27ac4de89dd8f6e2efa4dec3590c8a11cc09689eb0f6e26f465949d5868a5562133c23704cd273e46088c3250a1fdc9988541191d25962a08d2b183d15161fe8964847b08f44f5854492d72e545ba857908ca19042808707100121ee232887a8a8b1edc2a28cfa90f709e45a34545939a15143ec464386660ae423585010e0e32fa2a2c23d0c86114443d824d139e11d432d9351044a18142a281b30cc2200c93b8d3f12d61e8407181412aee4c1c2ec8795270e26724e7c87b046e1af2321c87b047a190c4e7860501d61edc577824714de19043838a5f112a1fdc3d085e91a6e2cac5a894171621273e32187b7139d190e126824313ba18140758a81048634dc5df86430cc227524eec237048627663db8b7093af2b841238a6093ab11b45ba82b9065e1404385884693a708c457649d195da091c53649cf95de08c4581410f857a043a43dc23d13d621ea133c64504cd21ee43d89cd8f6e321a43dc23d13d61edc67d887b011a1edc11e8803139a303c624894b177e0d8493b49cd940231224e4c9c917b921ee3db823d10f627ac67d487b8f6e08f44f584a5181e11d432d948d1a6e4d4438b86f92602312466a86ef0e0e21ea4e4c64109a9271e215857693831584aa849bd8ac2135233ec67d032515de22880d30d26364cabb42d585aa15da4dcc3f3077126de227835b252926c61ef8421093126b66958b6e8dd71bac28449ab8da239824d4c6ef161d269e3778bc6934b1bbc61146eb8dd610f24c7c7030e0e2c724bdc70317a925ae24d81450c09248e22b892285a70d2c16943cd89020f3245dc73b12d50e5e1cb88ba871f0ccc1c746d788f61b5a457c469115d127e49d849e92cf02340994891889a224234ac06b0d2925961aa93688d8342ec15d847306aa551c22786c086230fcc18848af834a2c9237dc47f143d196631486fa896f08ac45744638456553a13fc1e904fd106622f846308c22f5211ec56d0f7a10642cd823d18ba2c4c5e5862712ca131c628846710ad10663de8418896b19043314419927608f42cd86590ef22fd420c8cda894f12dc25a84a68eaf1d1c3ab49658f6e31924b1c175192508f64b1823d049e2c044b1824f0f76237c5ae49638b362cfc11b8bf48ea318e432d8593019a25fa2cdc8df1275146632d859b0a3203340618517036e088a28cc65b0b3624dc28c81b70a2e1d4249bc455030e081a400c2b90666211a3a8d28908561d444bf46ada4a24984271923e807f1ab401f4255889e11dca0a8255093102360468801126d1d8e3b187968b6b16d4032495d850e2eb4176492385a203744ae48dd91ba3caa2dad5430b69245622789a505d516d68da829123f50c9e1aa85b504fa0c9a360c9ef05d51ab69b7934083f718a40fd46998d3e53f20b2c6072781047617889530de5023649b941d0bd224dc4f5844f0b76197c08e87950f1e1e2404e809b0e2e162c2b7899d011a1b2ca198282811b263c04680651e963e447c78f8d05c2174c12c86c10e8e248c3d386991f161b843b5411d926e27ac227865f023a026c2c5856f02ca30644ce93872866519c98086ad0f2d05962b7865f0b16026c3ec89651229047649b89eb02ca197c200809b12ce162c2b7896328ba04724b1c09b12f6026c32f896512c5259e49b809b080227ac0b2865f134e51742c58966934f1f645b9808905c23cbc3988f2c934b10ac24d49a3aa020bc24cec65f2505266e4c7806492cf15bc4b3498f931e3d9c14791bc931f0a94aad428da6f20a3414d92b2851b4434146911c931701944c582a7051a47324c5d225052246f24c4c0f11435261e0e78ef0930b456c89c829b2235260e33792a4930319cc4bec67b0db91ca69be896b24be1ca4932496b8e461cd493047ff83da1ffa46ac8d512d63cda4bdd46d011a2c6c9a98b3292bf113c4af49679fea1edc0788c8692cb022c94149639eb23d2c14b8f8892bf0aec1aa90bb12bb0bac17e895385e21aac175494da5ae4d5c9d149498c522a340c54937926e) (ReplayFast.packedGroup 6 0x18d42bc45bd8ef224822c6cb5d0af71ee459f41df89460b4c082851b0af633240ef8891194d077e28d85a118021c6c94288c1103a214440481a10c8a0dac1f6858d0ada198c0ef80892859163628d86c1076631d22bdc1050a36518c25145798cba120c3cf883a8aef538c4fa45458cda538ca8844a3820a128c1218bb089470414251851b8f7a336a251c2d31122041432f823d0a36128c049451b8a361e8428d82d32796066ca1a81051c1215146458b8f0ac30fe4209451b85a611dc082823d19ee146c201812d06b216f47ff81bf077233244b88c748a8b2ec4653854187da104a28dc23d020a33dc251cbb1194e106e31f8254882715dc2a044098f3e120c32e88f127964d448018da915fe24bc05380e887fb281446243b9834a068c5f143b7a796085c80181b101c624dc28b43ab87fa1dec94a93a529fe1ba4501436f82e605d465143278ef635fc38486d106de07ac23e879f25310ba62b6896085a704144de42a19c5a27ca09cc139101d04163de810484370fdc220848e820b086c08282d3047a197c24f8ce101d2382431f86ff0ada32ec150824d2006250c07580ff11e2318c61684650a022002150c23d020a338432f849f05a6382465d81a5043615b493387650c7e03a432e879f03d6189c33188c1114e4a7c2e28cdf0b1a18e4310891f200509562b684d484370414313823d19c218fc5d082430436106c616421b85a6041432f849f24ce1d9407486ff047a338431f86270436250c80193cb0af61b7c075819b296a230210dc2d3020a197c24f92670eca08f4670863f1c12189c2bc8663174232ec46084d5034a213464b84a31372318a0f0c80f114e34ea09cc8a7253d0416169823d0272041412685a11a7e21cc40187a1080234dc36087b71892321c6598cd50dde2842082cd3f020a168443987a1080218fc3db81e1189232cc66a86c10dde069410d8c86820b34fc23a81eb0cbe34dc049863f03c2197493393cb063a4d441e7810515fe1e1c12a83aa83c334fc1f386270ac2200c3318089118a20240f0413985a604e4121824d0f6e2efc54090031c121e2c69b83b882730b4c23a8627047a0ba493387650af20c9c1db863f0cc6230446188a70fee222c704841302722a045ca8b75016e0694377851a8273189c31f8663118e1fd446187f71182213469589651536308c09682a127c602d40d2832d080e102409c44139c12189c3c587a1200625941dcc0eb12d62dfa1dbc13318862ee43c5894b18fd0c9e2bc92670eca189c32f8d37012618fc33188c7118a1fd44048e09064e27d41dc413982720eda1dccb9501121d4a193c63f0cc623044268a81156e281c0d283f309420ee455142e985a608f4439863f0ac21edc5df84d50f4232ca169c2e90a8a189c11e82d319c22fd431f81a3046e15e433189611182119c4498cbb274a1bfc28085510996335a169c23d08ee11441698237049a126c24c8c07080610045478bdb17ce36fc1ac81a5134e2f1c10d8bd285a708f41698c07064e1be44d39463037e104c5f343278c4e18fc2bc8663118a202446387f51182224c23b879f1b7e2a3c43c89f501d62f9c19385f117a5104e0d290b085a7189c11e86450af21f040d1866312c223044618413080e11ac2339285106621c4a318c2318b20b4c3608ab690e311dc6df88712a222ada438c4771b7e34bc075879f064e544455147c188a211dc09992d31b7e0d64a1986f9188631fc7ff8cd10dde21c2360c451283d106e4e08d2a85d31514313823d13fa0ba4670863f17ea106c2bc866317421f04616441b847a15144fe82e919c21e7c3138645034615e44b08ba108d6119c26a8c631976325c4df8c5685d30ba437c823d0d8218fc313841b138226b220dc6c10ac2106a2ded3a50e1226ac3f5441b834618fc23b86270cc62584461840708d6119c3fb85bd083634ac4b28a9b182e0d6409645bd96ea2e54377877b274a015c37f85bc85d3197c49e8fe105d124f611e86c10c7e189ca908891127a27045ed859d16dd24f631f8627034615844b0866308d6119c5ca89cf09423162360c47713d21b045dc893d18851b06603813313d2189c1ad9521025a19349ec89f68c9b19149988cd08aef05cc6de4545847a302435e8873034615142bb85610cbe127c11b86270cc62584463845b08d611bc3fa8c870c9a200c1ac92d28c9b354c4f045778a8a197c24f864d0af6200c1ad92d3013a10ac20185768c9b197c24f85450d7a08f443981a3046e3024313866312c22314235846f1012321c36083550942200c9ee864c943b1134a194545847a21cc60486bd034608dc32f849f0c4e15843318961118611bc3fb8bbf1a561edc2a24a11834a086a507c36b0765213e23b877b28661004a8445bd83ca18fc31385010ac2198c4b088c1082a224c2de4313834a068c5ef425d834a1da494f421b85720dac223826507660cbc72e884e8377085c10d80f704ba1fa40dd8421019a038c1899440941b09e4880497187e625c2505c26507f241724d6c9ad178d146ea58851a940f18fc33184d5118a2abc6478a05901227d24fec243046e2dba2a2c627181e2efc0d185610a89240641089010565151611b896109aa11ac23784670a8a3352478c45701a627f2251c48303d61e7c15d8e6d06ae03fc47881f709460c82501ccc30e2a1b443bf4a0181d6)) (q (ReplayFast.packedGroup 6 0x1eba2c2c0b52a6a02dc34e896b0b0a24ba4b5c965265e24f689e87ab231d24bea9a80b70d3a02d44b2866b8cd633c234ec5850d3923b6671823518151ebe7979163053a447a34ec0b506be54d405b8cf10d3a0504a40932f000a150c3d5915d22c6139c8aa47ab91da1eac11a826518551eae1328bc48d3b10143bd84810f5e0c6c0a8466ba456489c2798f6a80f701ec0de4643801e0034335428d801e360a05bc6f913060a341ab80b708090a364c1815d0df20d5c4c1828d016e0a0a146c6f9016a259417082db05ca1e7c8bc892f029a0a344c58b9f1a3a081c30387cd0086315c36393890ffe1a743d586e30c851a7634e893c92cb0fe41fd8c94925f4ad449749598eda4e8a49eca7321b61c9c86c4937978a03cc60a492f8eda0a32488c16326b92406a2e8da302a1097612e93f1056523c65d78b7d094a2db22f8d27f0be120e633792bb1b950976324825c87930f2441c47f58c8e1fd2476cc95046a2f62463c46d28ed23161f9957291474e7c997814e913f227c0eb81cd1e35227e7b681cb21b521e65938bd904562e22418c805106121c62259436901711ec4054199836a06c40cc424986b20922431c5f30b8520161e4946b0a7d20062b48a088aaf03cc383900f06e751949cb40bd88620dcc05e41798a021e6431781e302f2163c43887fb101e227c44a88050aae143c2d34643999e1bca091cc1d0f823132072c0f30afd02de9ef93a4816b02dc5ac80e50c8617ac05a40f181e203bc57940b5969a17b440088630f42137c09986490f3229b45a78aed1652163c0f180b502462012431c78710021144a19813314da2c04599870301de2aa2400c86309be1e840c9865708ea4d4434d8d1114da2d3c5ae8aed165215f4315851d18ae1d3405a81791b5254744028fa1102a0f0444794151001218e3c387ef8b4a2d723c3ca6d160208b4576464396b217ac07287ef0c8634dc4db941d16aa2c0458d89411665190e3f780e516b202dc32184df0f4217b43c38b4c8c8729ec5a685750c860d641c2809d080206fc5808b0f16aa2ccc2658345034e4322321cb0f16022c6c3288642900326a443547ef81ca02dc3f7844f1fc20d6c5ab89b7284234dca0e849b14f606fc59a8b03163a10ac0d386db067209e486690bf1ad2268a3f7c0e516b202dc40084df08ea195c688869b28264d4407b87a1169a17b40c993c30df22d7428e89bb18ae1b346618aff0ce2039c261809904da1b7443189a910f202e43f78b0690f33f5c77282a91f85218e56e8ae70dde2b9425986db24851e1e3c38b48900303945ac80b7169a2d7453d85a5112217b43c347ef817207cc58584cb21151e1e5768b0f169e2ca42b189a928310bde3e985c881cb2d3459f80b716b21e1c07287ef05ee20043dc886290031fbc80193cb11da200217bc2f70b1a195c9e5848312f2237cabd40e58f0e2d6405b87ef0b1a2d64a0981eb0f3e400c9e5848312f2237c07d80e924ce1d343bb816925322c6c93387652796066c80180eb16662ca444d88530faa03945aa486390c6009c58e48718c8e51fa400caed048a29b23f7c7ef167e50ec400485b95e608bc56f4801960208bc576478796b21e1c05b8801167e29b41228aed10b615e64bc857890c729bc1228aee90032d3459f9413161e2c6c1a4845f0572200442dc7b916b92006a098b1b11be400c5aa80eb0c8e14042b189928f0f2d3405b8b590af61e1c59f86f916ba2c6c4d486550902122c3d8878d290229ec474922109962d523c3c78716991fbe59f8b01047229b23c3c78710021fbc3dc8b0490770cf41998b0490031ee457b47878f0e2c443e08b028f0f2cfc5878b01045e2bb431a93d70aba1e1a2afc6470a02157c48847f583c6505c2c781228fdf19442b186428f83158c3c3c64f0c851e16599876916a90d361a68eb48ef30fbc1fa8b1e8ea724043ba466d88460b046e34385870a135a31ec4551aae0604071820c8c7318e4396952e8c7344c439f91648c4f18bca4e435386920d4c52e45f1a3620bca1c2c97707090f3e5718b3902f22c821c2c6cf277a0c92072c6470afd02de5ac838501ca2d745a683cf14da17c437c8b0f135202dc313875d1601189e26f94be8be30f3c53680e516ba2d34a0e8b1b0be22c0426f8d110f422bb40758b29016a216c93989a08be30cfc2be865101da1e144518aed015e4f521e7c0e516ba2d341e786f9161e26a41a2912f06b21c5c6a343cf969a34dc55c85f1160103965a6862714da169457680b5079e039437c89a91f610f3e5a6862714da169457680b5137611dc227895916360cfc31c8b011a221a6c075819b0932216c1e787ef166620f4426817c8c7303b419f80b50c7a216a313cc2115da18bc7f08b0f135234ac05c8815111e21aa1c2cb590b1a2d3459f89790c4e2c042bc8aed0c5e0e1458789a91a5602e44a588151636223ca098d7714d90e164bc857915da111493387770eca03a446f8b3308ba2d3431c8a6d06a60e143fb88631d6918e624181eb166619543cf9413163608949a8833d03360704516816925322ca2313c58d16b22d3431386f9135225e41088b33094a2c6ca408b55037e069c8584627967e16345ac8b4d0c4e29b42528b5f0c9e03bc58d881f28fa1f54a824627869e2d342f8821112f22ccc1ab948116aa06fca9945f1894a2c6a2bcc0e911be) (q (ReplayFast.packedGroup 6 0x52c94193c3100a340c13281aa833306bc0168475251218443038e0f0c0a0d6408c835b004251846418bbb1a12078c1328e1b106206646694119804200b409181af06b60d64074837502320f2480188db009e06d2016c1af06b20084a30835b065a00b40758145027a0a0c6588c8329422eec167cc4508920ae4369883f1066099410e8737059d0a0e01680eb035e0d641ad832d05ca30746268bd90e0e11ac3278283108a27ac42f8cad1002327a172c02d027a051401081af28c20d6c196830f17760b945e292db13d6310425b8b0c85cb112415c8c0b04ca11ac141821d107e1cdc72e421d80ca51ac4ba402d835e0d64010946106b60cb40168cb12a2e1c5c18c8bbb0892320ca508c451816342470d82b904ca03cc3cc8a1b19a649ac806876508e210041b493d107b900b60d7835906b60cb40168c1d189a2f6423580f30c9e0a0c4f58845195a20842ab821d191a066c427402d804206bca30835906b60cb41d38c830e0e2eec224855d06320efc49b8c330db600b417243bf98160ae4383846b01e6193c54e8283108e29ec422860110be107440094c919a50e9e0d7802128c20d6c196830f177611246228c0b057209942358283107e20cc16786ed0e6e0f240324375a7be19bc95f430f835e0d6464142e59ff63fdc16dc7dd0d7d0b0e1b582790eea069ca6d41af835e338a141c0f30da506e631d8d1c835f32c424f832d035e06e49e580e924ce38240cd86ff0eca311466983571136320c43388531086280480141b9835e0fd42208021065a3114605835708c2320c6b1822f24f22eea0d7c49f058a0d7c3c5849f058a0d7ca408c0b1a0611845ac88ed27164a1c52b4127846a049a0d5c4cb233d05b628a87508043008424f835b06b21be4a9a87172a2e06ac8d7816d196106ae9ed932f27a249a47cc829d23a105a67c18f9509c63de209ac4211fbd02de7b5913d03a241da010c1af0042013c9e580b706b61e2c37c9535200604d49ed84d922f504d613181ab1cc219bc13740b7804204d49e580b702d20d5c32e848325fa39849338021009e06bc09193cb090607ac3cf83d3026e06d68bd8737133505a624181eb0f3e0b9416d869f087a1bcc1e986e31afd04d601080b706ae06bc9e58135036a05a414488f31afd05a601093cb009e06bc05a80b7026a06d40dc8965090607ac3cf9179267604dc1e98d7f20161f9c678413586ae013c9e5848303d61e7c45f9179026e05a41e98134835f1b540104123828a400a08cd3cb090607ac3cf84932006499c07480a7814e2cf205bc0210cba04641af404f8282400a010c02106b60d64027932f0282053409180b6809f00841ad81af27b6013c37c953506b245ec36582831cc2213a131c26305860a6c1588f4e8587473c14c8f92835706ac16182a5054e3e4a161cf6b055248aa0d7c04f00420d6ca9a86f906b2048c0d5826f04da4f843378671001a1c5498a849d265a098c3038e130ef6253405a83f910f106ae8c791ab05623d0a027c795009d02de4f58004809f00841ad83590246124ca9a86f9009e4cbc0a0814d000a131c0d780b68247048c0b6c2651889048e652812317b102de4f581bf14e60014861829121f1013e00184770f3e013c05b84d304de09b43378671001e1c5416183c3093902de3cf941100d212743749364809f000c3cf8fff0992520c137826d0ce619c4007801114fd008605a802112ca013cab280b706ae1be4a9a8795127902de010804f2aca02d44b2814702961e7c1af80d305c6033c16c80b726161b2c00c80790506063c07080690c2a315a05bc76d11ba158c67c404f816a2594010814702961e7c02783570df254d49cf8003016e19ac2028357027a1e7c187831704fa0f349dd860f08b2080c0b640b796e61eaca41404f828e0d7c06982e305b20b7c3b68b73009e25640348404809f37d468c82a91bb5008605a88ed016a02dc4b2837500420d5ca9a913c80430dd402780b706be06ac98586cb1cc2003414180210eb21dec1ef84210ef906ae1af8375009e02dc1d3847d0ef606ac1ee83e108420bcc3ac84c700b10e9e1ba80b512ca013c36c8867074d0dd63ca804e821f01cc98287e2809f02d4476804f016a16144b28357016e44f489d83750e6644e40a6810f12990dd689d92d7029a1ccc89c4263a4563dac14e91c0809f161405a840508fa1dec0278263173e115c95a8d1d040e181c3e688f30f69098e2c280b5080a013c1ab8375021f1dec9d293a711e61b0c00c800d11e2063c65881730e62414a027c585016a10143bd892f009e05342c280b5080a0d5c5b982dd05ae098c3bd847d12ca1e7c62b93a70c2a1b0c21e88f106d233e4317884b1961013e2c284050ef60d5c0278971009e161405a84050ef611f40878b9f08ae4ad41038043032a4e243a5410f86ea02dc1df87371c01013e2c280b5080a11f41ab80b70f3e0f945cf815108ae4ad410387cd021e0bcc3ff804f0d8d0f9620287af016e2dcc1dfd33b025233e21bac585016a10143bd847d016e1e7c1ba814d125e000c7979163053a0aa488f910f077e04da1bac585016a10143bd847d0d3a25ac5cf8457256a34741038607008606549c487b506ea235c1f24971a3164c324b5c0b722c61cf48ae469d8b0a02d4202877b0d3a24be4fc8b9e8d3b101434e87afa74a236c0a8469d816e) (ReplayFast.packedGroup 6 0x17fc2a844978d8224ea20ac65f0f161b0424f41838a62107c40b80d503051026127840904622b82204c24f01262bd20bdc23102f503e611d80f8877749b42f843ab8c8e200208cc46102310e9e20e8b58826f000409b4397819e0e9a1a3c2370e35093e1be824e86530df419441058a16041218fc4cb0bc90bce0a18e4c85e3222c4508a1685cb09945ed42d58e0e25ea130d25f2476144c7e9425fa82e20dc438424984ca08720bdc17b1ae9063622e8be6818f16a41dd40c188f20d5c15d81e9072d023601180c106fa1024a0e841c804703041be8409018e077c046802304be185462b893a811b02f449d40238182008c04681bf0182031c011896712860f4c0d180891269031e060837d283a102205ec79f090239b4229835701ae02f4aa38928817b114c15d835701ae031c1d382f112a602f401241858be64caa060c0c1031a1322060c02306fa10240608185031a24ec6af9481083a07ee3de8ce106fe337a0c6c0c108aa0df4a3c8408830b197c58083d30d7a100ca3083ab13d604cc0df8be70ada06941f9858b21ad0306011837d081206140c6841d127652043de8ba1185a24b4670856d09021d6c32281a306fe337c33189610ec2230c23387f7197603041ff877b274a05bc3cb94e7060906362269478830b0f4c44886bc81f315dc38d40c7858203e428280c7015902f607e80bc8123508c04c403f97721dd45ca4035a4e21c42011c03f06fa102425f802308fe128449d879f1cda07ac15d84531b8200d412f808d0122063433b409188fe07ac15d84531b82128449d879f0cba03a43aa92671cda1bc413587890b3e1acc29982f2807f0df4204809106fa102401f81df08fe1d9c20e410385ca196201fc37d0812040ca87803f0fb2200c6af89e113ba5224059856f10d9040e01f86370ec20df4204847f0cbe04b449d81af01d21d6c182818d097a400c1308597030900fe1be8409007e0246124878b127500fe25f837d0812105408182af06fa102420a80eb03f60244a87803e81230b544ef80910c8215bc18f95390ee225241a38cde863f2efc3dd87f2807f0df42048103127603a4933831f0f1200fa0fdc37d0812105423f844d0806125c18d80e90c8207ea25fc7a10991105625f837d081211fc3b341fb93ba105440187d913c202cc2b781fa8993077c20e44bfa00624ea0c6c637097e063496885b915fe4cca25ac34f068a2c1201ac75f006911f6975882a88b31e3c1cf43c98576248a0fed4471c3103fe0e489868183112c31481fc804703fc23f81eb06ae0aec229802301ae370406043a786ae0aec22994c4849f024c20483a71122093c3ec43a7883a093e11b83cd049e2244169823728c20f22127c24f046e197c9bf83a7020a2fb2204c4590fb22244204446d8ce619bc3c040f181e24ee222cc409089a50cc0498409076e0ca444881df0d7a1164a3089dd08b7068c235862905d1116644885bb037e1af440180ed03461c5c08587071fd10eae226879f0755102619483b7012610741e9846b0f7a0f4c0d18409125a0ba2204c3d31abe102220ec7bd167d1026a1c82e887a71ef45fa432986520f4c3db88911a0d0f96a30813287a70f4c19483e5046e27ac3ec43e586520f4c20483e4882b1edc6804409876e08f4a3089eb0c8a442c942899d1182159c331862913b90fd654e8b7487cb0ca41db89eb07ca08dc11d87f087cb27ac0468a9d13c10f4e19480930fad0f36580824316dd0f26580824d151d0f0e0a98beb02ad0ca604987bd19c208f43de893b098e0ca45fa8cbb08b617a4a1c83c317422cfc118856d10ad0f0e49d87bd065217a4a1c845b098e32ec5fa83c30ada215c59f43c387b64dfa1dfca4729a10eae3f58c570e120eac30a8036876f0edc627437f8b1e068c31282370c8a07942b6866312c223044618415250a229c3fd837f1a5d0ede1d6889113990eb63de8c62874f0f6c3b643838b7e00ba172c899291104e619986d281270e0c09c82e5012616842518b2881270e0c172865d012651849e5819b09064d4409c81eb18ae1d349968d8b1a6e029c0b5843f293618dc5c58b29191e32ac12188c485cb04e41234183837614540c182211fde0542123c7bd192d062e31482470315024e09c8aaf012604e43de838316520e9c32e82e512ce18fc62b85811716323c1fe8658812704e455781390f7a0e0c1d382e509060ca432f80931716307c314863f29121fdc1d643a78b42325a1c1c13906eb1edc6594327a5c6383a172c9d70486093453a418b8b02272a09cc3750f7a0e0c09c84532796400c07b84830cba4d440f588df064e2bfc49c82bf1b1504e64488b3f11221974241879f0cbe062c17284a319c204e431b81af01d2499ca98841682732e84a9c865f035e3a0409c418b9122166a09cc63f174232ec66f81a50272062a1c1ce2506e90dfe2a6896e86eb1e8449d431985a61f62187cca7020a2ca2172c3b708110b3e2b784b485072cc45ad876916a509d6836837f0706461c13a920c836b333c95f412788c2049a0d7ce09093d029e0f5879f090603a49339003014e4f2a0d5c46b151506662288e8e823308d4247402da73e2012010ccb1035e0d6408c802128c20d6c1968c83188a00b40758145027a2eec684846d059d00b60d7802d08ea4a2430886071c1e18141ad802106b20464a8b87170332)))) (q (q (ReplayFast.packedGroup 6 0x77c2c48b331602069c1a890ca849f06bc7ff810b049e2f4c5f3823d1601093e077824f034e03e47f282791635094608289eb035e00fc0998451005a0df41288be716022f1c1b581df034a0fb422382e513e60ad431d8807015e547a128c451049e0dac3ba881b109203e4587834307d6099467f9497088e0e1c3b280af02de3924ab6424f9666068c2a2418b93ca03b42358372820b518c01fc1af110200fc0d7844f284a0d544b395210586129a01fc02d13d606bc099810502f6062c576803f16dd062e2c082e90486062c587417b88ee10049d2877b27ba50cc18b9280820b06bc4f58133005a1604082817b063a2dfa0bdc2e904862c6c0bd8b0e820b00b42c081af13d604cc17f824307e900b60d7802d049e49e4567810514d9093e016844f035e27ac569942506aa06bca6b8a8f15022a8c25b8a6c805b06bc12881af13d62b4c1be865f049e15b45478a9b14da068c0ef82650c7600b455b84670eea20743e98497159100b662b8611005a53ea127c1af13d62b4c540856d14da090e31f84d4831703bc0c5423d86d6069415083b284630ff41674209877a17f2100c4d7285e19ec3b141fb87d61a3a0f0d39f27c208220d7c1e1046202740f0820103f606bc1ac832906e908c60f0820103f6100c1ba420183f60784118946113ba1f642ce880f250a213412189e303f60784100948d0d7a10041189461047a02741ac910b1399090e10081fb03c20d1c35e822908ea196c4e68dd3141d08f64ee82430fb108c611e820183f606bc43941fb83c207eca3089eb035e2ee45aa8243011a32bc2ce8173101e4a141188c43040231fc1ac81ff0c82301c9988cd10802315c46786070c2201649cd802d141508c60d781e113d607eca308bb916aa090c0468caf0b3a203c9428d37136e19346034201835e07844f581fb28c22ee45aa859d101e20f412188e108ee0fe4197887f04ca33444258401274a1dec37f841083f707844f581af19ee04145aa41e1835e197c24f88a929020784194824683c31ef432f81af115227bc1e9849f098e153420e82670bd2337a0dac5310ed906be0da81af03c20d64239812d06ea08040d781e103fe06d40fd87d913ba1af40d186290ac108060d781e103fe06d40fd823083ff11cc1ac941f013a108c200885883c324ec0dac1e1035e12040fd863f0b76093c1ac878b025a09545948b8b061e2f6c10081a30c5218dc2b689610cc6101c23388c3191e1fdc20093a518ae1dec4db89ed03fe06d43088c1f005a50040578ca1068a0c7a12ac24f035e12041ac812d0f1607845948bdb06fe32aa127c7bd03c207ec011c541083a325c121802283c307ec0d781e1049e1e2c1ac837d0b76080412a8401274a315c3bd89b7252a233c0da860f0c0e10840cd8059273609d417a85950f2e16e4351830484eb0df413686290c7e0f3426a84130e6e1d0c13a43cd969e554c5874255835e1e2c0fd81e1040218fc17482550c52119c204425584aa2cca174cb01046e2f9a127c1e10c7e095420e41e1835e07ec2a0878b06b20df4576820116de128c1bf8bb50c6e00fc2008c57136e18445ba802d13a900fe0d185bb172a00fc233881d0fa6125c5d441af835e093c1ba81fb035e277420d87d8835f07840fd8e09035e0edc1278b8b16522f6c31483cd034611ac17441af83c206bc70481fb2a4218fc17f820104aa0fd65808b0f153a2c6a17fce092a4208045bf83f516dd08de121841483c3093c0fd81e1076e024c17f8b1f17ae2e0411b845a8813069c17442ff83c216ec04981bf049e06bc0fd8b8b079a2ca40d283b708ee3ffc17f43cd848610220f0c1fb03c20f34253cc5916fe2c6c10084148587129c18e841505862c0220ac62908290f360f081af08ee07ec7ff83cd094f2ccc5ca851b17cd0f362dd81bf040209e416190a3034a2c02100c9fd13a60f320f0c1af08ee1e7c12781fb0b7634dc32e926701d222fc80193cb1b161d9437f80eb03362bfc373826d082e188c0f08b7f094e2c6a0f0c62303c22ccc2538b9483c3188c2328201099e07843c18b4f161e18dc4a58b4c899f0c64506420186d618fc3308200894f090c2b0431d96de0b0c5ca423193ba08c435e420187d60c749c041e183c253e20f1ce9b0355039607292e7035502c62c7850103c625b452f84d1099e22543fb88a102c21fec10085a70f361e7405884a68aaf163c2af84b310ee22520d7c1fb0a82093c20e87bd048618a432f8c63192e105425b8cbb035e0f4a161c3eb058515463de8c2c8a9b1ef465d45418f7a2e8228dc629096d0b0e23582c28a2b0f3c26c89628a0b4bbc9e18077044113660b9817717350bde17b8896882b06942a0431d90a621543ea88ab29650c665ba82651715086603b814e83f7197c18c9461093e10740fd821907a6068c11b87bd097d07ee18c9461083a197c24f8415049e16ec18e81fb07a50c769e58e09102e2bfc9c44319863213242288415049e11dc18e8dbf03321be4264830f0a0a300426c8b4c8a0b16ec0828b01161e26a4a198265037e2ccc0d390bc89b308dc0ef44c98a36041420e44978c7e159c265886312c110563de8497082a1b045fa841d034608dc25fcbf50ada18fc2dd8cd7099612fc2fa85f30b8622b445887d510461544765940c897f18fc4b0866308ce230465d8893114e4e942e186ff097b) (ReplayFast.packedGroup 6 0x383a00ac0151392518426f82072956400c3038e1302c624746e784a3029649da251c15506b21c5c20a84110df21ae2103c015027a49da00ac47508a2081c10686072956089407b8aff00290cd623a84df08a2085c24a8207041a181ca55822501ee025c19a80430042055a24ac451019a030c24a880a8037081c10693030035127608880c908ea23947094497a2420a7479841b989020aec0dc80d308ae0adc6e5445b8792111422e876d1cf20ca201dc453087a24cc01d80cf08b511ae45d87290e5e1d04934445b88424bea223c28f224235a420ec73722d10c562a391568507195c31a882f062a2d9447d402380460a0a20dc0231c79105601195168043008c01040b5804602d2209c02314e510460119534881f008c586440d8046292a204c02315690ff60118aa087eb008c60a43eb80462c621e9c02319050f360118cf88793008c5dd43bd80462b321dbc0230f7d0ece0118cd2875b008c56843878046340a1bfc0231a090dd60118aac86e7008c64a4355804632c21a3c02316b50d0e0118b58867f008c54c433b8046311219bc02317790cc60118a6a865f008c56a43298046302a18fc02319e10c760118c0c861f008c684430780462b5a182c02319090bfe0118c4685eb008c67342ef80462b1a174c02318d908561f881a108c20cec076821485cb1d9411e42d3801a006417786c285a341f484884e3210d0b3e01180b5048208ac2b18bec848b2a445b8824517ed0b0e124823504822dba15bc2bb2a5a4aba13ac249157e08cc59f42678c5a3aa2124c02319c6099c011827519b6338c1248bf52826318c66b85ed19be0adc31587070aad0ade0118ce30bda337c59f816f02ea05dc5d0820f192d09d60118ce3049228545fa424980462cfc0d1864b19ae338c26582b7115a22c43ea88230356318c124827519ca157c32a896919b509260118cd719c61c0c2af888d0bda336c5d0858304910ade0118ce30b86163c2f68cde856b191c3d488fd11fe1f4c3ea84bd0b8109d60118ce30dfe1c0ca3e8ce481cb193c07240b18e0e191c316858f0ac614042bf87d5081e1034058424984ea15a412442a19c2a14e2124c02301aa338c1ed8c972876092461642758046338ca1d8c2d19b609d42618cdf096615d437786f9247909d666b827505420ad455f8ce1001a2fd49f292ef0ad626ca15ac02305422fd413a8ce1001a00440078ce30c6a038c3f488fb19be010c0a88b3f01d6068c9eb8ce5129e20743e982308543008c4178ce284ff15a49c34275804617ac67142678bd6338212ac6572352353433f42518d3e0a02127d4131b1509361fd83f31561091e2228811147d090e11d823d890248c211dc71d28f908de20f93188463191c2c789c4843b0cb448982c905963ee2107c6351aad08262b48a7a84031ee45b841fb8f722efa0efc633095d06be15c8208831b14b4936418ba1f640b41099164830b1ee4659418389ae1b24100417f8046338a0bec85d044a107c6e2417b86620ae44c4416d8f722b62086c0232ac10416011817e8207008c0bf8abc81f3008c38b858915ae4e3464240dd804605fc56b409382da060a046c167032900b6230818c8047037449d87bd0046023406e802d048e2fd4049865d04fe1322011c0dd005a008a046c1030476023407c410381ba06bc4a140f981ba00b412340dd81ba03e408187a10d79040e0d780dd01f2200c11d808c81f3224406ec0f9089e0374016837517b6388404940f9820a037401681af06ea2f6c08689eb0b42040c09940dd805a0dd407c844f12ae00b41ba80f9020a0edc19b80ed035e27ac09989e5103e210c40e885101ba54840c240f9820a06bc016837513d604cc594817d076e03e40bd8185805a323a0bec1af005a0dd44f58133021a2ca4082864513ca03b419f92850316230437f849d0ade1d940c286de82072e2c2b78102821b00b460f4105805a06bc55740dd834e05f2016c02d1276077c228802d035e200c3ec824d05a60df404480dd0d7a49dc93c83611ab63a3c08689e081bb00b43ec83f903be06bc401824d05a6191408289e112ce0b4406e81a302de257c4cf846b1399041601681af100615bc0ef8451005a1f640d7880306861914044824d020a10044f180ef289d04161be802d0fb20b4c31d82c5020a09941fc81af1006022479d933f00d62f920efc02d0fb227742ce8813101205cc01681af100609343f0410d84ca3c7a081c63f020504169cf93e1041d00fe77487da805b00b40d78943007e093420e403f8f7a197c01683a7035e00fc4f781330c7e499c3b28e09128632ec0d283ed046217cc2e288b1101a52dc66b403f805a00fca4087bd07a6197c1d381af0266068c25f403f805a0eb401683d30cbe06bc1d384c91286279440d87f70b3a150493c855106c6042c086402d820a00b470485a113d606bc099803f049a2742082c02d01d21bfc9338e090b4211dc0d78105089e259c01f941d0b0219743cf81df04862e5411e8b7e83bf1d941be8b3316360cfc232827903f6214c4218307056e0c240758f0a820b00b470485a113d606bc32f81330c7e00fc2c081050946090c2d08b7506fa077c05782b483bf0c642c5821c820b16045768103161d00fe0d78a8114da08dc55b402d805a20d44f5803f020a06fc016865f0b0209440d7813308ee093c85d83550792)) (q (ReplayFast.packedGroup 6 0x45920fdc05306ae1c5c8a684bf058a42cc1dd913f03f6085c0a2885c877704440e78f31029a051c0a0915f069b3ecc7fd80390a1e027c05f87e510de40148b292f30629085e1ab87172166014c8a684bf287607ec0a68f310f2a12748b284f10bda17ac0c983ff17f507ee1ab871722be1e5439e916480a717b402940c5930a10fc89d913709ce2fea029c0c500a6051c02382bd0985014e062805306ae17b41a684c324da190a062c583050e053402984bf28760d5c1ad85ed0982130c7df866f001a4c541618b7280a7195c029814b028a160c8d48223044e0a1c21584bd08f60eec94e85e715fd014e06286d50cae17b450a8053097e50ec1ab835b09a21e5426084c30cde003498a8b73049209040fd40c5942a014c2f684c10d52085c06280f7097a46a210bc05306ae19bc35184d5042e1b5c98a804722f1135635480530cae135406784bd044a17ac57f44d58bda2854261421f8b6624420a8cef303ae4122029c65703d6000416f82d705ba1ac4029933b09a2054407b80fb0a2e24cc10f900927e512fe05a85830c66035c1508375097d13460a086910445133e3bc939d164112fe25f80b50b06035c1ab84c68993236c46b8150898f17b49a4864327e512fe05a85830c66035c37882ff0a7912f620f8e34896f01649d944a7a162129c79744af9a4e0372253c1c720a9128e85781c720a5127685981c720ad124e87890e909c24382234c92b0f2a1f4222dc3fb0491102611a8408887f429ca1492d6881f0ee40d08bfe881308ac5cc43f58f72303a1dec7030e0e31da1d6c35b04910eae67484a518dd0dfe2ba8260869b160c06b8a1502a20a3415e433f870e0ecc1f7845a867b1c0c3838c64860b145c42e42ff8c12385215ec63312d23a5c308944c806f00dca37411d879a12941e940ad857a0314056850702390a2622e834c8453135ca1786cf124107fe19e83f4835f050c8014139835e120c32e80b10f66499c37f87651c120d0c1d9813913de07fc1c34139a4ce1d943c58d3720064f2c1e9833b01d6066c2328139108221444dc41ff834a132c32385c9115a1f542f783aa835f02c41448021093e11d469b849b087e07fc114948d0c0a1054075830f0f320cec1aa83b307a615a41b58469066606ba0ffc49f0512008404e8475016214140ff8401067d07fe69b837f099607fc20a8717060a0bfc19991f4867f0ecc1c385690e0611a426582b58ed20ad2144c7a1093d05a60b4828909d613949224289a4ae13c491b42318b064f5a058c0b104620c7c1f580b481630c7c19882312796066c80180eb060e17b446f8a1514322ea46768cef19d205d405842318462097e3dc8cf284630c7c053824882f317b40c940b99f2a074484d40a78bd6344407d869b282602e428e89bb1fc2362c36682890ce21e8413786dd0f42029c7048aff013205e436a809c82f3124c8bc40b9a8261c5c68880eb0d36066c00a8475066214143d085ed142a34dc12f833f0e0a05e405c8231185e0eb461c4231871e21043e98cf5046233a20bccb75071e21043e98bb504622ea205cc7050c921be407580b9077a14dc0bc8c3c877b496c2658c3481731bbc05c433f8df205ec383925b067e0ccc9058141028a0ef47cc9265017213a467543bd89962eaa19fc4cb186d02e619980b9241604f47ed425f99fa2ee467b8c4304be32ba198c5ed05ee0054a098c7b16362dfc316817528260bdc00a8b7f142a34dc63a8c170ac6140422580b90dde502a17bc2f7077a504c2f68c7d0f72317a17bc5ed2796066c80180eb0bd60ef4a098c790c8e0fac63985630a020cfc19892670aa61d9417b43fd868e02d21dec24907fa0ef42f594130f7232021fec3bd0492504c9e5819b11be2c5c4bc830718aa2dec1f88445048255ca1f5c58311ed0ef612487b9077a504c64343bd9ada4f2c0cd900301d60eb4a098c6e875b08c446583aa86eb285405a43478c66160ca2c433fa82617b46344331899631e2193c655090615e49a882ae860f28542bc42b3820a0f4c1ac832e84bb19bc45e420781c2081c4a88f08840f075481d9034806b4b9401a417b98921bbc67d40f9934e300206ecd9d1b3e34640e38db8802b005426f80dd0a32008493b40dd860e137c1974023a0da44bc0e88f5c8037010c0209576802b11d426f8015040e128c00d80f91b5236c432e80dd07d60cc41a3802302f6103a06ec4a3040e005409984df01ba0c1c20483fd0ed21c2c159825d11fa0eb44288d5f0f460dd206ec015040e03e46d484a308ea137c6d8865d01b903e607c830789be041207cc4751c1e03ac9e5801b0946081c00a813309be1144204833f07fa0c1c15c876918a6286a00dc47508a2126400a9279016a128c103847508a2006c07c8327077903e62288475040e006c00a84a309be03e4344849d065d03e62288475040e006c07c82d924ed03e62288475040e005425194ab0c26400c1f3813324f202d426f81e9087a0da4082841501f24dec20444a3a4ee114423a8499040e005409984df07ce0414a87833108120c1c381825d26f60eb41b58d5f06e9006e106801b0c0e4d4224ac89f227d0ef626f858927961c5c20a8105077a158c8af83359f1a072c87a40b7816e0cd479781d31e010cd60ea81d720a9081e2008d3e802b114400a8495066a083430394ab028a4a5200ac015040e) (q (ReplayFast.packedGroup 6 0x2fec81a417988e60d6409692d302f108763778bb0842f1cac3a187370e7a44c489791a7225908060e58f0083f71004aab41df843a3f120dcc59906f206f20b6c16d0372461c15691aa83730a9c14f920282db477491582a3231d046623c943c818305fc1fd834f02da06d4194810d093e03041e98e0d2216102c9428861023103063879481070e049c222844308820f2419d8355009e03040dc41b5827204320b6c24b046a0cbc09c832882d305b455f41379576090453e412b8a2a13645c14129a3b244ac0e99068824733a43778c3482431cc43928f98823b045455f824115010456125823f1741040e39f909a81f7484c90e84e51ecd031609c8102817f1b6c1bf4055a72201549178733245901569c880550e4e48aa02ac7212721013e1ad804f093e02fc02a804f06ae0d6c062927902fe0cb420d832907a60d0c1e4910b07f611146d640c5823a0ca202ac04f0042114c1ad8055036a02d40bf82350651015602a80bfa006013c010845301f607ac24193cb06ae362c3a68371057d0156027835b093d013e1ab835b287612fc0278055017e014a02ac055017e013a02ac357097e013c02a82d506b60cf420c83fb0bd612a4255808f03464d7c4ed4055809e1bfc25f835706b6195448785bd1242015411481150cce116c3c4878d018904569eb814d0f121e3496b40bf8e0e0cc2029c0530e0e2d8411a8b7680a708ac12087071795013e1ad943b097e02fc1ea8137022a0d5c71886bf0caa014c2f6896902420a042f5919904fe051c0278269059e1b6c1304121a8760d6c0a68123059e048411a83ac8243023c09084b30db63dd2090cbef04822da208ac0bf026e195402984bf28760d6c08a85bd01d225a413483d5045205a40a686ac822b04a409b40bf826e02fc08a812122ca04a63c48920824315741ab8e310d7e23dc140873722c5045609b80bf0f3e0b140908115042e37f42ae83571e62125c18a82b1222244fc16f82d705ba01a448041158aba13b409483571c6223dc1408ce9022a143416f8f2f0552443a094c3571c62014c0a3812911ee33a2090c137017e014c8a6879f00a60d5c0fd812b02423c9a095c3571c6215740a38141009e04a47f881df263604ac2a3914483f713cc2738f270bc2451205fc1370f3e014c1ab80bf229a451c718814d0d7e3c9c8a481219bd20aa4158829d220e44d41a69118817f014c0fd820106ae38c405f86bf22b502fe05f84f109c63cac2f09150817f0d5c71882c502220a3c7d684c90072446c094812110de1f9405f809f1fea050414e8f2a8253142c1408128851f051c16f8f2b05520192100c1fb0b0604dc091879f06ae38c402f814d0d7e50ec25f814b028a08041478334869b0b5c16e806928890cd62c182e187562ff2147c4f10fbe34648cc86cf2afa1b9c01442018d7e3cb47d78ff7051e08043ef428f8d7e077c289916305c22bec5b94201a3320e4483085e720be128a0fdc1370caa0d5c8af814d029605142c181231e623ecc7fd81fb09e245943c487ac83f7077c289916905c2444414782a9224235a48b241df98ce03cc5fc413780a612fc1ab8717026e1844329865703be08040fd866522bd07ee02981370c22077c0fd83570e2e12fc329865704023cc418a911105c2107218ac44705524592100d43b06b60b3c1348200859f10241678b6683bf160c0ef420186b650ec1ab8315040209041ad8bf48403080418ac23504562e745bb81a3198108061008b62859f09045f64269859e158c5b382351731085e0a6834d22bd07ee09b814d0282194c1ab8717097e150c0fd915f062a3fea0fdc65728760d6c161413786ae1c5c02984bf026e07ec19a921904d248fc0a68216866b074c0e681d721064394ab58f7884d307ec09b83570e2e014c25f82691ef2072c87283d509d2418491b426983f604dc1ab871700a60f54134923709ce1e5492242698bd6150a0fdc13706ae1c5c25f81fb029a09a419a83d509da13841dd922d25e6488a1ddc1d3039a0eecab5909b25e642321ddd0fb25e643b219ad22903a6073484a956b21e909a60fd814d026e0d5c38b805304d217ac1ea85430f2a1ab2134c1fb026e0d5c38b84bf07aa13b4270826925e6150c03893f50bb2426c0e290fa84d31e5492b41fb826e0d5c38b81fb04d20f5427684ef0f2a3e52134c4bf113e0f5427784e120c23e0a0fdc13706ae1c5c02984bf287607ec19a83d5113e0eec3c48fdd07a23db40e98f030f1e17b42f581630322064c82f81c104d20f121e8c1d709ca488a19ac357097e1c5c09b83d11f1a0cd41ea84e520c249421e8c13706ae1c5c02984bf042f051410b83d107ab02c453d43d18f2a0eee8308168842f088c53d808f0f2a2de20fdcc1903f605a498580790f2a227a0fdc1fb1d7a0cd40a2957e83f7227ca3783d503f63e340eb922883f705144e1413786ae1c5c029914d1bfa07ec10b913f0776457c0a68136877744fc6fe8357058a0d3409bcf3105324484a37807907a20f54985813727450d36088834c842f07ec02983570e2e4534a1d82c50222085c8af83bb069b051c0a0834c87770d5c38b943b00a607ec10b914d22be3cc427785ed01620eec21f421787ce1c5c0a68145042e418423483bb0bda10fe2f5905703ea1a5a1ddc17903ea0ffc2f38930842f37fc6fe91a9044e10ac01b8795092e) (ReplayFast.packedGroup 6 0x3fc076800717521e842f68ca129f233b207fc11919420c7c0768007175253e407f411982322244679411997fa046418f844d012250cc2f58123162a33144a08cee82472ff450e8cc50342100c0918206823304645fe80ed063e001c5d48b49159233b4a15840702c233cc4dd8765132227ac677416181da001c5d48b492856102c3438c3509422a5c63741198bda0c7a076c0ed101e4a1418f816116461e8457c811902e227ac4bc8283026505c63d0817115f105860768ca102c2100c3d085bb143a2f84103416181da048c64e87a1193a1134201943317f6081a076c80f250a0c7c09180ed02c205fc0998091221631aa0bfc7750c3a05fa0b0c211063e2d1408c8775198a25e40b040ed96920c7c091837d000e2ea45fe869b01da33cc7048cc515fe1b541f681f081db0c7c2f6812301da001c5d4817306fa064c68880eb101e213441e88af198a4f74a19844f048630d41c78c6e84870c7c688831b147105fe662897919e505c608c816195f22d2ca818a66824717ac18f4119863e02448858b1481db02c4099400781da05c4003946104c103b60b885a528c6001c2f5801514f633cc66283e50ed200bc07684a908e61a2a076ca7b0ea62ff2003c00705ea09840098cd7002a2ff453d80ed094a0ba2076c0130d82335a003c01319ae18d40bf841f04164f34215811902c200542398a7b01da0274003824302460bb458482478e721cc48964007800e1e5431c4243a25e1cfc3ca916282ff04640b0863503d205c4228801528364f547cd849b14f603b4a0e8dc70cda1be40918dfb071617b4a9b40ed865a02bc6378cf314f650c45648bfd19d21944076857d128905c60098cd682c318d432a8ac4823302c453d943b0026335c5fe8c3508a2507c54e8c6e8027058408c80b1002609dc1704161863e04642c1863327ae097a08cc7b919e60c7c4bc8cc50232117c00992c104ee17b42f58ced02662d241f88161048e2ea40bf8578823331bc009c2431592090c0b8825f04ee0c7c009817f1691004e1218013058a4a5c08c846104ee54345d44171823233a40b88ac885071dd4662424384be120418f865502320844a4089790f6225a43c682830169046612f8bfd063e004c1629413252e120432a87b10eca110c13b948112f204cc662845d02322d244308647034a229c94f80ff8bda33b2009c0ff17fa1ee4679831f186a004c13b82e512f2090c5af8cc50de24a141c6886125360a22172c17119d1004e12f80ff17fa30d418f84810caa1ec43b282771592004c650948112f233bc1bb8cc481ff0b945d487b919e60c7c222941304ee52044bc85ed0266331467680ff16910b9618f802718690b462ad84051e490ade1b2802706cd0a0e13b8cc5037e2fec4cc427794f602c418f85eb04be0c7c53d84850f3e4f2c179897901d24c0c2eb82830e99098608282ee83b705d40ed942a840f287466281bf29d903fe0d283f12ae5005e26b867b0cf24bbc00b8019132d03860708207039a03fa0bcc193037e0f8c0bc8260833f0fcc644417982f2067c0e481c50ded067e0cf82d084770fe455341f787f60fe41b9419f833e4224270907e833f139c0cf417982f207da10acbf104562e720fbd0f121be138c873419f89da41ea0b8c0b5020a08e42308211022207dc679817117524a6c0cf41f784721d720f1c5eb0265067e6748bfd06f62b220bfc5eb026625e4662817f24ce49e41938765252e23e4650417f8bd604cc2f6816082e317ac09985ed0af205864bc8cc508ba2b245fe8ced042a26441728c6e8233123c1f88b48822f08d41208a70817b1ca4235873d0e6e480a056d413027101f60cf836d02e216440b0403b81e6231c50d88450eca20840f1401388a61e7c0278397090202f415d8e6d0d260aac19080ad0e1a004c4ec94230076024408b8249069e013c22980ad002601f45d4895d00961afc3ca89b4822f045c327803b01220e5c3cf84811cda1a4c15d804f064202f422980ad002601e40fb8119049200b4222822f02fe33241a783ef091e218494283a9016905fe08b803b012209241178481009e0e5c3cf8e6d0d2602f422982ab056e02bc3178627102a223c01d84810576013c1cb879f1cda1a4c05e845305560adc057817f10d5045e01d8091072e1e7c2408e6d0d260aec0278321017a114c056801300f207dc03e811905560adc057827704922f9c60083ef0c5e08f43b2823b04d60bb4376811710d624a44448369109a0ed20bfc6ed05da09ac121403b872e1e7c2408e6d0d260aec0278321017a114c056801300f207dc08c82ab0e1a2764250817f069e520419f4013802600ea179d3cb00e6400a16ec0ab087907c60f881730c050b5e4e392d2857f02a42d742b18a022092156c9fb0a110aa697592ec84d309a40e581c7209d09a685581d1207d02fe39690fa812311cc1ac849b084602740fd80bf012209a42c1878d0bda26ec41c84c084d311cc1ac849b084602740fd878d0bda26ec0ab804d10724fca048c047012105e624984ed09ce437205fc35908e6126c2118ab903f602fc319858312d205949eb825d006a372a05fcab908e60d6437c80b5013a05e424d8423025a4b4ca0981fb0bd61e542f681bf070a09841348e4d02760bcc36d80bf09260a3e20783b9198d09a6025873f0e72495492184e51f2509860df869714f6))))) (q (q (q (ReplayFast.packedGroup 6 0x51c079854b016a00ec02780f90df24f542f5817f02821c5c4dd8979112205e202ac0210bda0bfc2f580a706b2013c02a86f9027a0344079405580420bfc2f5803b014e05fc1ac804f00aa16dc07c80b501ca03b48cc81418e0e050493240e585b61e543c480b70e0e063c44f916880ab029c02a804d0c8501562f685eb09864fcc1f5866f27261a8c38384d702823e34930833724a100ee053802106b2013c01d858307d625a42f582ff0e2e17b41bc805501e6051c068813d02ca4fcc351814104ee03920a0c72b0e7a1cdc934413d84ba2f04a25838e81e718cc2c192cf0a7a1aa426340e5a2be0194814821321ea06fc25b84011f1a0a9491440558042160c2f68359051a04f415e403b835605fc027832d061209e41c88471080250cc210805518760ae401d4055809e05fc0d5830904f2015438283590e2e05141c884010df203cc25280e5203640c40e689a880ab013c0d5817f00aa10041c84055809e00840bf81ab061209e41ac8717072e02d42f58705014e01543c493db054e06fc44e814108a24f340a3889f25c212520a0c0a7004217ac02781ab061209e40bf839700aa1e2415393db0bda1e641b78141000a0c646118ccd19a233243fa8c8e854f17b4238946328660dbc21084b707bd0156027802102fe06ac37c830904f20d6438b83970bda02d42f58705014e01541d2946306de05049978005096e0a9c0c543a587f2323a1cbca1d0723308c3e08cc886df02d437c8193072210043ca81bf06de129c1158b9486df26941aa8bb1051e0dbc82143918df202dc29b808f07f21cdc7b34309804214741ac89790caa11dca7a88910bda169417489bb0356029c02782db1c6209bc2608309029a02d40bcc78d02f10c2637c84d3056b26946644279809e1be40bf835902f609dc38b834124ca05144f342778e0e05fa0d5c0210bd605fc23283a5014e00841ac804f065a06ac13c87070682191c10382770b060fac38b81bf21ea0ad40d28b0284ef03e41a0870706aa09dc3a28bc311b2140427b42798356029c603427786aa1c1c1a0887b251a1d120d5c17f065a1c1c07982790612211441081ab201e06845aa41a78c9e163c0d3820711c6403a0bfc17f00420d64a308451279a506c057816f016a17b463a8c7b06aa023c05f827682ff0e441ac817f16fd0e461ac804f182d05fe05383590042112c2f585ed17a631fc58d8c7b011e08ac0bf438f89ae03b20fec78f03f90e361038fe68717341c3dc8ce0870f17b4a25437f834e2cca1bdc0591dd21f2a1bccd0b0b6e187c96743778162300a1b9c08b1e110dc6047891686db081c873436b8e2622749d1427781620d7c13b888486d347c48e4828b23350d968e291e705164652003c4fb000d0d7e27e800686b713d4003435789f2001a1aac6db000d0d362788006810f021c00343418ad2001a19fc4ef000d0cee2768006866f13ac003433589d2001a198c4e7000d0cae27280068653138c003432789c2001a190c4cd000d095627980068313062412a42d388ae0b4a15dc2bb0cd904ae09583ce863f1e7c0b4431d82960caa18dc2e904510bde17b8138862b092455f43118bbe1a02187c6a32691029e0538138861b0cc409c42f5815a356a178c63511f6010c46442ef83b253da174c5eb00410b962ac85fb0aa907fe1a081fe85c30d7c027836485af17b401042cb950608bc56042c98bda199c332925c85670aec227847308790a2619e824b04210a0e375862084ff00542f59463037d063e02c8163037e518c2ed818e8117022c00342778c560bc212fd3d5016a1fbc12f80d5002a1c0c13b8b010bd603bc554813284ef4f5405a80d514d909862b5800684bf518c599424383d207ac08bd371022e2a241158a7884231c0c3838aa483f31c5c19e83511ebd07c619c8c5c83cb01b47f79275037902a629485090152053a0edd15f0e5a44aa0ecc011003202620bfc1a303b503ee07d8006825b0b540d184aa81830d3c09540bf8aea001a050c0a10e7e1cf48ec40a1a44a1d0c8ed4085a2623d7c0e8906e81071e54041873f017d020e86787252199012e025800680fb1aa49a44021804203041d34021820a0cbc0968021013a0414197812d06aa05fc23b802125a60f2422481390652193c0f2840d0f4a12141f389eb08020edc1c3841306860ecc48181730456119c1b5933103b2118c40d8083010a17dc3fb87c900fa1f1405081f8825b05fc23b812d020a0cbc1a181390652013c1598359067607c411587c1079251841e642078996001a0f8ca9d07a505fe0f893dd03e204141978207080605fca3086c105ae1be42088717082a124419d417f83e20d0c0bf830e840f07c404e417f820a0cbc09c817f07660ca41e483d3061a11cc096835483e30d0c082832f0042100c1ac82b3009e28740f8820728c21be438b8415245e0fcc1d94207820a0cbc19d813902fe0c7419b822b153907c6082832f0042287402782b308225184187817f820a0cbc09c83b306520c441e44171a7fe458a0b0c17302ea306a091d079228207447b74119a512089420b80df0d122f3206fcda915fe037a07fc5e501fe3ef41648fd081ff0b1c165919c81f703eca428f6309d24842047c08f000d03b613f8006816312cc00340138b9217e42e340078026335c0768a7b01622d240768007175208fc56440ed863e) (ReplayFast.packedGroup 6 0xe2c010807b009e0ba401d8c2919ba0e9c343880f250a0c645f889791c8a32da10ac215046a09045b543599e4e0cec79642e39dfe0cc477d422985c608a419f833b1ed10b8e9098f67069a4892114cf6304aa48520c2c33f22910536878833f21c1051e87c81cb22c5049e195833f24a1042e31a863c80f7013c09382e306b2051c01085ed009e061417186f9074e08a40d185bb0632042c03d90b100b207d499b80b680f70c64010820f13e20604858807b06e1042e0a38021009e061417186f9074e08a40d185bb0632042c10791a513e206040a58341247a3e2c879832b00f6493a0a3c0210bda013c0c282e30df20e9c11481a30b760c6401d8147029a152c8d2836f076608d411582cf035602fc91e43b3896e42c21b7c2e3024e0dba184c4d70cde2f3c9f942e3830a0f6c11483a7009e0cb4171811f0765042e1d38319061100a629d92cf04ba159428184d7021600a21dac79508b1049e010865512d20b8c02781850df20ed42dd8319074e00844bc81bf05ae08a40d1832d046a049c85843b5804218d48d2814b27ad049e9c5881b0fee047c10e8127147e0fc46664185865a0e9c11481110042013c01d818487670fec0934185862a4ea409383f107ee323c4bc8184845300ec08883150f7200842dd83a70632013c607865512f225a40df8be7045203e437c81a5040e43aa1d6c29900410eae19590e68753081c92843a780760e962bd8278872f1ee413c42998b06205c06a829887234074776832b20450e3e87090e906563c5a1c6d25f067e3e4a1bfc33b069a3e2a1bccf87069a48e215ac2b507d214da1b8cf2f22960cac8aa436f809e0d6617187b902f50b7616e862086a709041fd837086970cdc795419f8b9603a41748979144a067a1a1cf3122ae0cdc1959165229a17b4a1f4333840e0e2a18cc03b015a0b820cfce3115fe067a18bc82f00410c2e0b181e4861300ec161421d843a2dd2171c03b04910806253820103a2071478c4201840241120b2c1651e5505ce5da817305b732ac0ba8b8a82c305845ba42d9980608ac11a8b9a859b49b42a58156858b1f0c26e877e816702cc1629149064e454a162c33b06624512160d137226a0ca489d42bda44a484c194921c85734ce43cb426786523d92078c32923e502ce8a891470652456a009c34300261a6c059826701e22c3a133c0b50076160c1f58969013a02444c6898f068247fc39f879524c102ce1a180b5016600ec2c183eb12d202444c6898f068247fc1998b1a81670b141a180130d36097c53681330ae2191c059826716b902ce1a5857104be1474576878716021bfc059830a8027004c5aa42a7837e36a423a80a70cae36c2133c78715da2c3c580834b016611bc3b9401383360d049e18207002602d401082670b060fac5ae80910e061c5c9284267868203c40108a6d04be17b43c38aed169e2c3c1338b008027029c08686471a2203ac0098b5d0e060b9444b87d30b86163c2f68b4e802714744dd86ff0eca0b944658012853318cc33482ff1d2e4b3c028838682171a7c07640f1816a49e41468b5d0b1a507438b810b01e21e1c3818ffa851b1e9413ccb5d04f2069e010802d8caa02d44b4828d0b4a0a641748133034e08f43b289790bda29b401680ee834f0a342d280b50caa25e417485ed12d204cc53680ef04722c02077cb2d15ee2ce407781a6851b02d432a828d12d21e1a146c299047a1d944bc82e9051a17b4153428d851a0a6411e878928fa1e3404e831726424b5a153c02d16762cb457b8a3d167100b65998b01005a2d5451a8b4e8533195405a896905d204cc4bc81bf021603c418d8b0106fe0e3213cc27916b90a3647b80b484f306d4241865d26a2089480182e9016a18cc4bc93d701d22bfc6d48a150daa28941e085111f3e3d1213bc0b524f215ca137cee1059a3d72132c34504ca0012034c0891a363c8c68c82df05c60b640348b7284130d4c532834b160906ae5cd80b11731067e07685ed27e5063e3ca8f0e82ff133c9ce819e82f33dec1938f8681e74904929832b1f21029605280f282cb456c1a69146827b04f47938f2d06523ca20a2cf09028316fc794413d827a45241959152827b0cdc1a6914481e7148c28440998bce0082032c163281201e41e58ebd18262b0c01282c10df500160328005281200148c280651e720cdc079406585d2019400291850a864604194917f00661cc48c34065800a461404c806481e74ef48c0409986760cc48bf930f230100160799181027a3ce4010814100ca0c9c8bf830f008e179c002806b0131050601080f32302050405a8583040e078a0a0c13d1e721e548be8021220607340e990b720b601b40b18043075e21f40a181e50bce0bc499b413d81e64604195917f2806416c09e81d1220504f61a1813d00ca03cc8c0832b22fe43fc7db940320b6440c47d81d103e6049405a858314b104f60798335230103ce9798f39004217ac3ca940122fa0a648b840e58a8625dc0aa40d19f121cdc7c94055913e125479881cf216500ee01d81ab014e05fc0108359009e01540a685830df203e4068898d0e2e0b6c718847712f22244a7a826f09a5034605387071f3245a45f38401245e075c05a40558076029c010817f06b2013c17f8055028e03cc37c80f901a20b6c3839265041245a2068c02100aa17b41ac80a705fe)) (q (ReplayFast.packedGroup 6 0x3c940e1845705ea0b82034c0b5002a07dc0138111019200dc03480a301123c92051c6950ff21f6a034c47b004e04440648037016a0314051801506a204441b3879500d1031634a804115d60882051c0b5004e0d4408880c9006e028c22b80f12571028e05a802706a20444064803703864ae2013c0c9006e009c0668138804f03140648037002a009c06c8118804f0cbc0b68635018a032401b80b5002a028c20280271c5205f49c288b5044e164c9c4820a804f0cbc00a8027049a0dac16f9124818b02d404780c9006e03dc06980ad019a07fc06240cd81a64e7c06680ad002a18d4051821b080a0daa07bc037016a0054197816d01ee115c48482d102ff0fec0bf40f7865e05b401b86f9148e3cba064c03701920084475863502da078407b8285052e3b7c78f82c715350a5e04780b4850b03dc01088eb019200dc00a811986ce0efa07bc02111d603240b68037016a00541a883672571032609c803b006e02d432b8635279a23ec4bf841f01ee19fc02180c9011e3c8a064c015050900de00a80c9023200dc142c33905ed086e34a822710ba131410541b38bda4e220a5c635085e109c33f820a8233032418381b4819306d42bc80c88203052c10d40c9836a00540648119152626bc1968635057611fc0b6817d14260aa46e2842702020d440f481b315a652342ea9177055906ce31a81e1016a0d4411d808f036610141e5879511a908ee243823a8367081c7b24119823203240da817d0c6a195c113897f0ab6082c6e38e2929e207042f39536823303240da817d00e604620bec6350cae05f208cc0ff036a00dc064882f052e036e31a865701b61f3c29180a302c606cc1428118852f00dc2c340ff806e032400a836701fd0a461948f3d05223d2207fc1b511f6058c31a865703f24f3420f8189084225fc01b816d01920784002829711ce17ac3ca87890f1e2bfc1ee86cb02ba0ad41528f55069203fc60f42b59ea647540ef8240852f06d431a80c903c2001447d816303f24f3420f8189006e05b483085eb15fe0a4c152828b07965022149cf551eae0ca47ad428ba3ae3d4c19b91da83f34f34213841f0cae18d44bf88fb03d619fc15f88c883134c1c2d68188837714ec29c8503132a38e4076836708f905b60b6806d075e1f6c47d416d8cae2174112806b083e4cfa01bc1b50c6a05b42ad93cd041600dc34a84c510b900de00a81b502da156c2028531016a18d410593cd007600dc0aa868903763d4c0e590c48377075c0e68f0c806f06d401d863502da082c9e680c3019a19fc217842b002a156c2028531016a02b406481eb027e217401b81bb051602b438b803b236640448ef8303061906ee38b840502fe0cf48ef416d815a00ec0da86350192078400a841f044e251c0dd840528ba05b40fc817f02861e420ddc22701ee107c4a380ad007606ec36b81b1019a0bc447d8157260e160c05a86f90e2e023c7708f551eba3d7c28983bc82db00ec31a81e1080a51740b680b503f2050c3c8828b8df2075c15a8f5c83f305b405a803b03f2055c101828b03ae074c77a428b9ea6074483241f98d2a131447d416d8076160c06a8817098a055a078d33f0d2a1fe2064c0c90041031600a80c4819303c4a1d801508ae23ac06480d90c6a082c33f848302d103c647580c901b2115c31a820b0cfe120ca1d80150cae03c493c80b5004e092c04482e103f103d600a840507261e54a0440f18d2a0ebc11140618d8a0182005c00b00c71b1401080618dba50143c481dc807325e4010400b801600e4030803b0bc203c4031806d27f60a5c14591aa81e303c49014063a39e0ca48e54061807647a439f92428073002c01d8acb0da23cfc0b6400b8bc2002c01c806300c243e40a1902b02923f5c01d9203159646aca61805d21310186194806080c7050c0a4803b23d2407c7e790e31596465ca61805d2101018601d91f315960a8c8ce4039a296458c1949154801705240a183a7007600e400583b30076480c8e78293051648ac9fa91ab0726228c16982ee807300e41948063205500e681280612395002e01d8111074e0ecc9018fd72056473c87c90990072027c17c825902b6002c3f6916327fe03d21d9c32923e60a5c8e543a7807647a48e3829724850e0601d815686df3bdc839832b20e10da611c827486cb1c8c1184127824e3e32118c23123c90d4e910832b242d0d26002834907023d4c19591d6869347dc1958f6086333bac809832b202909be9b692f10a7d099605a858314b5086e10d923c824f049c91f4241865644a454d81251f8d03fe00280ff065609ba118cf59065647ba10dd24f06563e2a0eec921047a38c20ccc14b0e761c848f5833f1ebd052e0a58327066a3dda0a5d235067e3e0208fc365064e0da203dc03b0c6a347403d8c43284201ec31a8d1d195e00ec0cc826480f70e2c027c5a50c6a347401d83070492301c6218349009e33dc37c86ef225e08d405a404f8c6a08c201dc2d70076092402782e9063201ec603404f8042013c08f91a502960ba403d803b0c6a4f5c1c5411f823e0ba403d8cae823f0e9c08f817707ee08d419684610436219440481dd03420ba403d802119a21ee44bc8d06823f0ba403d8cfc809f09041b7804f023e0e9c03d82e906a633f21b7c07b05d22ee2120c319074e01ec174803b042a2e7403d82e90076) (q (ReplayFast.packedGroup 6 0xb601080b501ae02b42c180210d8a02d431985ed005a00d438892e5287e1b9ca2940d7818e0a3408340c7804202d41a38021016a160c01d80c702ae035c0aa80eb02c20d0400980e5021620ec39f830d025e493405a813b0296533409381538e0609e20a5c02105fe16da09dc4b10a6a0d6c92788830e46224c172410b804202d42c1803b01ca04ea063c021029605841a080b50b0600ec0be854302161b6439f8e5523de0ca409791e50cae02b405780c7017a0a3438b40c7818e512a085c14b0a86042c39c813b804205841a080b50b0600ec8f78a15025d042e010814b0a8605841a080b50b0600ec08591ef027604be103812e82770dd4010410b804202d450a80210062052c2a1801302c20d0405a8583025e081c926924f0276042c8c4870724a104ee010814b0a8602d42c1834102c204bc103924d02fa0204319803b027612c40578535061e14941ab8153110603ac34988930b2e0b9431087030caa2d7209dc021029602d42c1863302da04ec150416d8042004c05a85830076054c06b84b482c3008414c80b482970ff4010412f80262ba459d822f15f9042e42d8b12806b008431986c50069041e010898f0e2e02d42c1803b042e457a066c0cd020e3e4419d8f96820f0d3419f9262819b491c7bd82552481030619883371f21005606682108003008400084390c2610bc00a810b0bda064c060809b007605240a1849b05d646a44b486f9016a041c49f81611b41041e16180b48183008400a85eb085e0304083849900261e5404583551a71041e3cf81068183008408580150bda064c2f580c1063e0674009808f1a25030601081930c2610bc01d8969093602d40478d1301823492085c021002a0004309842f086a17ac2f694750742417c085896922d602d4977812f27ea023c0bf412f800210d43ca878f0735042e01085ed20be1e7c9fc831f020f163408a808b1a3500562178015029651d4010860b041606042f5816d041a01243cf838b025e041401d943b0a62042c0d186f9020e370c39c8dd4820f00842f58001085e10d403c81f5037e041c341416d8042184c217855b044a4d440e0412f8f3e0c7c082808b046604bc5758d1a829700843cf825f0b19005601085ed002904be0d182331b750056010860b04161f342f592ef0042182c106818d0c2610bc105804902964e2411287cd27f254dc099812f04be50cc24c849b0f2a0c7400a89ff071e1cc46ea412f8f3e05b42c6817f0f3e04ba0b6c42f086a1e243ca83df021a05b20bfcd311a720ca4696414b8042182c106820b009210bc3cf803b0a62030c0a492d322d6052c2f581050bda0e2c05a87cd2712068c9778d171b9a0cac6e4408d8c4216bc046417d923600820b6ce731a520cac7374109821205a209cd443004104be04581688233092c1894111a1be439c19490f0821b05fc2674109846604161fa8bf481ff098405f8ace81ef1b3c07ad2ed007601c410c406d80da053a078c03b01c90356a1f80af8076011c05740d3864e3c4a00ac0d30222041412f80d50266005411981a3013609fc78440d981b23caa00ac10501aa097c088813301a6005404d946304fe0d5407880db17ce0fcc0c740f19e2e036e0d28be681b307347b340d58bd60412069c1050116097a066c23305a9032e2c7812e8193336c3dc8cfa818b4aec05e40af809a055a051c1170169024e1038f82811342ac8578329215101d601d809c80d35004162406585ba0a0a030c061016a019411a831480cb009c5474061804202d4125802704662fb46af8c0308aa4f34057820f02de078c058862b0b1e169c452888f0561009e0138139021a009e417802724f202240498d5f002a18ec030820b11724f34065868515260d7433f8429029605b432b81e9263e1884034885d036e23448c186730cf6386417e86dd00c901a6013863b24f202240b6806111724f34065820b0cfe024c15780150d0a2a4c1ae84290ab601d40344093804e18ec0308089041622e49e680cb0d0a06cc42e81090bda1f32030c027011249e432b841f26a2089403080db105d018632b841f044a009c04486b702c6028c030800f03f10186013808908aa1adc20f8657044a058c0c49351044e042431d927903c2108c0b6801500c2024c202897901fe0d440b4409383d2009c31d865724f202240b68427083e089422a86b702c6062404993510fd2108c1138109019a00540f08061018a0322066c5210aca0e22064c02724f202240b6841f0846089c31d845503c21adc32b822502c606249a8810900c21d3407f40c584120d4411d81df069e2a52030c65726a20aa409e806106461b2c0ae8371127e1ce47918241224d024e22a80270d6e107c32b822502c606241138423011205b493c863b002a17ac0dd40898076160c06a85310126205c0ab841f0dfa010c33f4027804e06d201bcebd120e4c02013c02708aa005432b820f0302061c01b811102161464a1d8517060a4d440f280790852022406283930f2a2dcc2468314818b07f47a34089804e00dc10781870302145c01d8519060a079432b810b26a210a403c845528761ff4034c0f503fa3d1201bc587105d009e01b80b5004e01a404580888147005415b4089822205b400a83511e4602244848366811310140bf8f2480d3005401383510222032401b80b503ee01a420291250112) (ReplayFast.packedGroup 6 0xec174878d005a11b404e847908f60f5c04b406580ca0774011816d0f66107c4748789041203a40c3813b03860ba41d1878d005a025e046854b0f8e0382046c03b009e18e2032c10b007638c404680fd0276077400c848102da1e7c3398023029e508c2188423086e01942e7859e811b008c01d802b1c621204056879f0ce219cc09d81dd00721e341d1808d0286025c28480ab28d1025e339879f004600ec01581dd0f1a38c405683a3011a0ba4085816d0c4207642cf405380a6414a046c02d05d2008c09d803b029e038448f824e80ff02b40d7871680f3008c07b406d801a006401d823b0a2e01b2033c02301e9014e8278329209901260c0810b001e0034284802b0205008e0c0810b0046029433c804905d2135a024c023014a19e4338803b0292019c36e804b0e7200ec0a4813b0046025c76d80a50ce219e436e806700921cb40549202809349a492d83292491008e1748023019e012416b8981230501260a480232a96033c30d8619027e00b416b87950f1e0384073804902ce064404682030e9e038c1cd88ef00fd008e067861b0c32019c0a48023027a17340bf402385d200b40678067029204fc0cb80f902d6014c0118079015a400c38b803b0e7202a438f920480f304ec11681b50585014e09f813b0076027404881df05060f1c0de92d30936113ca9e402380a6033c07c816b005a04fc03c81b708f60b5c57f8023004e0642011c13f200602b438b81490076008c246833d0e7e02e203cc14900a6033c07c816b005a06fc02c81bd00f200e4082822b046a0b5c5d09183036a19cc13884d281f3065c0168053019e186c30c8067029204fc01d81b3035a080402485ab02ce0234618859f2842017c07c8104835b00ec0a480670e720a4c05481cb2199065e067817f89ae4bbc33d801905ae167a02fc20d0436017a07cc0f9042602141c740f987221cfc18c40858e7e02a2029c0cf01f2014c09d803b0df2113c24d84712212260c04893df027e077c07c861b0c32019c0a4802d05d2093c26b8083010a04f207cc13b02921e54016910901cf0b5c174861b0c32093c8c180e080a704ec067813f2212014c11182d72305014e02982e90276260c26b814900ce04f40da82c30059014e09d86f8809f00b409d82d9021e0b3c029804e819f040c01886ed0076040c018842503d210b40f5813b0936039c067821d01f2092411787391bc1039e16b81970076040c212843703de07a409d80e705da07b4012819102fe09cc3ca8425086652ea0cbc03b0206109421b81ef03d204ec07382ed03da009421d80670d4a09ac3578875032e05fe081803b029200b4110933c80cf04ec01d81ad24da0a1c02684bb0ce205fc05281810b52019c081c6210003109c000406783d2109421b810300cd088639f87310045040e176953c810b024405381e3030e0b541158703177d020e01d809d010a088415b81d92622020c0e2879502050ade39f87950171088609d803b0e7218e47679168810700ec0414085810a44c483781d9038a4c4486741a197661da45c8419f834a06845b5415581622f8a094c02f038a425c84783272109043e1038214808700ec1a093c3021e010c0df8039066602868f787390e5a1cfc9279251234e4932021d3c3021e0d04056830d0e0e010c38b83a90715010e01d93c305ae07e416680ad02c20d040cf86d5044203a45128043014204a437180b303a61ce4849410f814e00ec048810f096e055215ac03b27b90ac68b1915d066245520ccc4af0169049e0cc8127020206641b242af83a63bf2021cd1f123a010c0d8c47b03622062061c01f0186097a156d1e523ce0cc48f14245848a4242155cf151e220cec78b42a9a3de0ca48f242a7a4a6498c1949240854b07ac0d9822500ee25dc23f84b90b990a860da86f8848b421c194907c847300ec18086f502a908b607c836901f2291c11a8248822f045c2b941a9835204143dc8274835306a41228239045a2e8a14cd1cf20560c0c934427b8f8a20a413d41f181ae07bc95641a985962a42063cecf0076121c06380b103e20d141928c2511de06a2027c0b1246d00860278020852f0d0c010426584ca00820eec1dd0041067e0cf802080f701ec010428da34a0082014c02900410a161c3802085070a9c010427f84fe008212fc2f1004107960f28020849f0b24010424da59e0082120c5b7004102460488020847b0c6c010423b860a008211bc2ff0041089e4a38020841f083c0104221849e008210dc23d004108662d28020842f4f5c010420d92420082105d23100410826a3e802083ff26ec01041fd8cfe00820fcca15004107de509802083c7506c01041e18d3600820efcd110041070e9e6802083774f5401041b7a35200820dad43b004106ce42e8020831f23ec0104189844e00820c3c51d00410606332802082ff18c4010416d8caa00820b0c657004104ee2c18020825f19a4010410b8cce0082083c6350041035e3198020818f00ec1a28339184e317c11b82aa81531b641498337069a478a04bc6e5015100d601083e70076075c0e681291eb2432c0218097061500b61468021018e041c0488021007602d42c1802d16ba031c08380210f7217ac1c28b3b0682081c926873f23dd00b6010802d018e02d42c1803b006a44c4395912a806b1d0c010802d016a031c2c1803b03b5)))) (q (q (ReplayFast.packedGroup 6 0x1dc055800b0b0e000c06080050a5a0ba40998013040e09e47e887b9024a299202dc10b0302016a001c0c10216060400181d10172016e8b585b30a5a147c02d81028183455419b91628173426419b908a8157029c02b837100ee02ac05bc2e9013102ae0eb879506a5029ea0182e90f2a02dc04cc013074901de00280571f020ba403b40878216060426184c1001e19cc338895b0a12040a03bc2070265016e028816711925382011d1830622008a02bc0a900ae016c03b8f9302420ba48cc4077a0c20d348b18ec5021606040028087023604948158fd700ee0a949b64087869a051c762810b0302001425882a50b0e09940b8807704dd016e054805706fe0e3202bc355014e4ef405580b9239e096402d8295010e134c13192030ba60becab3809921323f5c26b93c312ee4664a1786b521f240ac14c80570762056c04f827a81730814055c355248602a6174954a814f3ddc050c2e905ae0c2203fd2ef09ae00649e2400b8016490c7bb83372469002e005834d06523e0203cd22b242e0ca4910406780ce0cc419d907a80cf4224193907e80cb023c1aa80d0807b0b8c77e403380ca00cc01e82a706760cc491c403d8066019c032803d06524c8439f91f8807b4c8439f91ec8067019c0238065006600f4a25805700f21ccc929407980ce011c01e944b00ae00cc032833100da1cd4900406d8076026a01ec02f00ca00cc2d9803d00ce071403683310d2243ba036c047276643da01ed08f0662425a019c06700ca00cc01e406780ca01b4033837906520cdc7bd406d81823e1c12a925280cf0b5c295803c80cb49640328f9706560cd49239263021600bc0e581d121fa427410f85b300a2058c0c688c880cb4964032809b000a498c1939247008e0a12032d2590096498c1939247008e01947458547205d0196025926300ae00ec39d92088097001404d4043885a109424c8242806b03cc0bc833f066a48e2010c00500760ba407282d70042012c05780d5050a091c1584021800a00ec17480e5005a008406b81f9075a085c08783410141008601682e9000a010c01d80e505ae0b341a080350e5a1cfc39c806524c2493492f898327be4b9410380ad00420852032c02d000a1e5403281cd21e6094487a4065a452242c913403585d2001401d803500be1e548ec405f800a00ec15491fa80970ba4002803b01ca0d0400280b30076018c0ed401f800a4aec01d801f0d46049a00fc03b2576007a024c33706623bf2018c03b018900ae574819f1725007e00f80830055002e92a832b1f25001616b800b00c60012011c05f25790016002813b1d9e002a002c13b000a130401d80310092008c90591e923e60cac7ae81430a9e4062011c049006200ec09d80050982002c011871f23d63f2c8fa91310a261e5404e91df0916081c1748cd880931ce43968031007604ec00284c10016008c92d924922d20cac7cc81430f2a0274063922e8063002c011803b25e6239c0a7400b80760194018800b00f2007e02480832405002e018806502760014260803b003e012400587391f26490c19592548093020c39692688017007c09d8005098200c439c800a803f04ec00284c100620194011803b24063f248f3804b23e244b40418513028601fc80b801f014e4334109820705d22ffa00fc03b00ca050c80b80312406020c03f80231f9204ec00284c123ce144c8968e590302042c081949b22ee012400f93b3219a084c061819120d62d9a018c06502760014260803b130601b4018920500ce012c8f881430a9e405a053c5d102d60792018c13b1306019c3768031000a01b4032813b09821cb492b924506563e5408581810286442437986e50206460c0c581b3014b300c042c0b11801019609d8005098200ec03286ed1306029c036c13b0501019601d80650e62002c03c808480cb00ec041803b00571cfc392920a800b008c09d803b0cde019495d802b00da020c05280a9014e020c002926881531aac48a86f8814b00ec03292bb00da020c33780a5014f1cfc392920b0a5647ac1a683291ebe136c8fa40a58076019495d806d010600ac33780230276001490292691fb214ac922806724ae4594150832b091a3e540d581f32136025e0ec94c6800b19bc346872d2412480c35d87a70d561a9c002920704ae1d1c380876b0b76081c26b91f081071c7c39c8731240901b60328023027600ec34c806d02f6020c3dc82488107019409d803b00461a64036817b0e064aec05382b5284206ec0168193010501b601d89270d3e00ac02b86a10076008c34c86a50d46019495d868d0276032403680b124921cb48f4406d80da0d1445980052416483412b86bb0e021d5a036cc270f7230fa015c1810056109c212841f00ca19c4339802302760ba4236809700da063c146824f2a6e142204bc6710ce6008c09d803b044a06c48c1804880db00ec03282e908da4f74036404f83260382015c1810216008c01d804f0056025c33886730276070c24d806d036e089448c808da306040a036c78900ca4aec01d802d058618e2027c0a5012e1e2403292bb004604ec01d800d0986070c24d806d009e050c037832505d20232027c02302760034261806d00ca4aec01d814f027a03f4174804e814b19bc03340978ce219bc09d842d085e025ca1792ed2b06177204bc02303861e2403292bb0276) (q (ReplayFast.packedGroup 6 0x38a03ac0d70ce605842938533082e460c2cf847f2a4a088a037c16102fa174c02885490f8e4fcca25867300de492c299406f81ae1dbc0fe841f29e6070c0c9403180160584018806585ae031c7df403182c211ec02482248053002c01d82d703f20b32005c2d70016041c10b8057287e4fcca2580310051015613c876914c500a616b800b00ae50fc0838217014200541748029026605a404c8069020a08cc02a4057809a01440c7402985d2016402b400b802a00a408b80a105ae174c174806f009a011c028805927ca044c18a80650016413c778833520a10196032839680df0054014811705d204cc05082d7287e130c06b821700ae0154034c3a50346041202bc2d7287e012202ad0ab215e0cc4856402980760b5c16680d7042e02bca2580cf01aa031200ec2d70ba6005417481eb03de07a40f68395003a06fc0148055022e0014057802500de0374016402985d207ac00e81bf0c2a18340508015005200fc097405583d606fc2128433073236e46cf8ddb095a379201fc1e903d6001409981171b720e0c6f6402985ae174c3c4802904b602ea014c78905d207ac00e83950c2a183400a82d7001a4fcc23681a7025e07a40f58005022e4cf407c829b1bb900760f681eb05ae174c174801d00b23a1ca1f80ba803b0e542168433002a0b5cab483df0f12007412d80dd074900762e9806f0175005617482d700520c2402a80750136007400a803f023501560548028807f01d400e81e105d2004c09980db05d200a416b8069030500a603a809b003a078400a82e900260b5c01480ed0f1200d4099803f0096036ca31867c8097012c86f83ab1e29012e0698335067e437201fc0fb145200fc02a81d501a500fe0e7803e805301d404d801d03c20054174801305ae174c025878928060ed40f18a29026600a402a80db08e226c202ad03f066a3bba025c2d70ba601d404d801d002a0ba4009806500a215249f987970096518c10c846c8097064c9ae844d1db100fe2df81c91df500a6130819c803b0074036809c803b09fc00a82e905ae08dc04e803f0076064c03b80d7025e05840df9433089e0dec01480ad0a790056174801305ae001404e801504fe012c01f8193021e108420f8425089e04cc1b0801d03ee094c2c3811f20c20004085818105d201541ee84170a3e0dbc02b81d7040e3bea02bd04d209e0cac77840558216060416b87890622048c28f8102803b0ba400a81bf00b2043c227841f084200fc002826d003a0f743c4890c803b043c2278015007e0ba402c826d000a02741b0827f06f606fc09982d70326012c830801307b2094c13e88f3037a056402a878f287e35a4001811f06de05440478ee700ae3c0c77d8edd1e0e3be43a386bb0dc20c8404f801c80ab005417481bf07b209fc16b803f0326012c83080130f2e03a402a410f802a0ba424c943308ea06fa02ac13d0246074c0e8810f1059013e0028586807f0ba43d08a1d037d0056174801305ae005400284731f36126404d844d009d0056002858702160ba400982d700aa005410c8891030e1ddc96e819327be38c4a98844f01c24d2401f853e802b0ba40f08005002a004a02ac1e1000a0ba400981ff002b026c38b8055025a084400a837282470384830836f027a075c77f8ef906523bea08fc2db06fa05dc0b940f7840e022c79440f59e36074482340db8346036a032c065007903a602c81bf07b21c643cb40e381ee038c90e8255243d038e19b8335244901960328a29038e075419a90d4814f3c5c1988f1480cb00f407b8a2903923c5c1988f1280930ba4032403d807a012484483352121019616b8009015a0264004869100c901de05a80ff00ee029a056c285200e03d2048c62100bf23441888796809300f40248255210d010601c8040808b06845db404185d2011411b8040808b002416b80d715fe130a020c04100120b5c57f86748083002416b804d24da4fcc339918302fa0ba4020853302c206fa020c1eb037d007e25d801e80130484091803b276655ac02280e9016a0024056906100be019c05981d301923af407185b480134ecc091803b00820b5c25b85d900be0244ab5806703b24c449d98045008202cc12f80088123003c01d8091078503a69d98041001e0764091803b024a4c4407481fb078503a609281d9262255ac9d9804120c2048c022806700be00ec40b80b3001303a42da94af001103a607480c90796038e071811f06760cc48c840e9890e074c14f8ae303e603a2092c1f90245019e033824482474c8c090d06101d9046e155814d069a095486f40d381a63c42087c2671ec504060b28255030903f619a833721e103e61218de481ef3d9c7b283311ed103d602c80f382c204ba064c0c90579039e002803b0187030c118405f800a00ec073805e81d33f0419d8fba81cf0ab4193833b23e1038e151811e81930324193833b243d03461ce839f08a64ed2067c005015e4fca064d21506624842063c0d7025d030e0618327067e3d5a061cf55066a478a060c00500761cc439c91fa817300ec3a192028157001401d91fd0e7e497a053cf67055e3caa03bc07720ea075c828407783a2075489c40579e66048c0e98f0480170ed40ce400380ae000c00580a70201002e001805700163e047c583311f25002e0058255066a4952005d25f066e493a001c057000a) (ReplayFast.packedGroup 6 0x18c10682e92a960014099815301ee0842018c28902a500464c0878900c60834174802b2a96005400281330022026c1d280f702d1004601f819b0056001c17480150f12552c0318031002200d427f820d000a04cc2ae80d705ae01040fb80eb004e0e94032804f026d019611f824b1736013e103896c8083016446681a8807f00ac17480150f12552c031820d000a04cc0c08131008200fc1d2404180d2081c855403f8f12018c106802b002a0014084401185d200ac0008005002a0b5c30b861b2306167c1278011008100c63c4806305d2001c015954b0002001400a82d70a4600c401ac0010302001406b810303e207ac21681ed086e00fc95494ef037900c630d91830b3e093c00c87db006100ae00a802b167e0e5c015c06f000e035c1748035005603cc0df402b8056013c365800b000e05740a5404f80160ba4015954b013603ec3c48015009e4c241fd83f9192d013e01c800b0136005423c82e102d20d44061404b8f9a4fe201ac08705d200acaa5800b002a00d40528248806b002c174802b2a9603ec02581cf039a1e2401a8141026500ae005802b01da418408d806505d2002c01580ed280209e4a1780cd07c21e12015c2e90016150c0158049011500ae027807100d6002c01582790336005417480b3036600b409987b914ca2bdc130820704264082027c02b009e00b43ed404f800e002c11b824c8057002c174854301920734059400780160ba405a800700ee013c015810b00ea150c032c229039e07341ac80d88057001c174854300560604002808100ee013c00380b5002a0ba416b801701f2010c0e78d188057001c174942f00ca020403b804f05d2001ca0080b500160b5c015808503d6058400b40858452073c1f0828f010a02fc0998f7303460dda042c03b1e8901a6034838a810300040be4077a0c2001a03ac2e9000e234c18082d7020e042c82f823900ed013e174804f2a96001a032c0a9000d013e00380b500160ba416b802b023600140c0810b0002013c00b405d849e059c61882b8809f010c6dc402b800e0ba42a140078056002c0328007009e081c86e404f809e01940058007009601b4015805d0e860db202ed0cb064e4322015c00b00ca013c00380750122012c3c480b5002a0ba416b813300f600ec015808100ba0fc424483e11996331c05890c6810301ec66c8cdd173a02c40ba903c80eb435c86a832721a500ae174807b05ae025a003c0910f12013c03280b50016005417482d7012a001c042809f014204cc10a803b014a020402e83e10056025c222809d00ea0724244906680eb46ec48b83b11995017600582e90266029416b8acb00ba0ed448283fb00e9029607d848901cd028616b81a31806032c5b7409f810a001c048878900ca02d400582d7014a027c05085e30325029600a82e90149021600a82e9010a02960108132810b02d416b81a3034a0214050815518050286048800b016a013c3c48095014203ec01a81cf091216fc07380ff1ef9028604880b5000e02543c4878f009e0194005801505ae026c0ec803b044e531c09484290b7e034408685b0810b02d40d18065010a0584483408585ae0292003c04f016a0ba416b831700f6068c60180850122013c18b80b505d201ec0d18c0100161e24174807b013e05bc18b82d70346300c2c786d90c56169c4528887000e020405f835e813f02742df9211039241ea04ed21b03924212003c0fb006a073c2df8006812b013c05a801505d2025418b809d00f701ec09940958122013c03280b50016005417482d7012a029c04f80a119b2337405880bf228d02860328095002a0282053c78f0016005416b816f039204ac07d80d10852089a050c0b5034a05844838cba813f05840e6822301f601d403593f4812b02d400a8095013b068c5fa4095802a0ba46704091809e002c059800b009e032403280b5039a022e1a08110811307240444065809e019202fc0010216060417482d700be040a032c065010f01bc04d4075a0ea41c4193907280df00540104065801603ec00a8065016a005417482d700ee03fc037803902d2022c7958115091609d418b8bf480df2bfc0df8317266d019607384890491011e0538f12803b03f4874825521cd003e007873d0e6e02e2007c0c10155002e00e801505d20b5c005805b001e00a40328047061e00c2032c0b50a960382023c00b0002042c0c0801d05d20b5c28f8621008e00442cf8c310e921e5a023c00b000200740c0810b0a3e188416b82e9001e00a402d8015000a4fcc339859f0083006404a803181c20e92014c0010216060402c93f3098619cc28f8388801f002c000810b0302007417482d7001e11ec1128029010e147c04840298002042c0c082d71f7e1a8c28f862112fa460a007c00b0302001417482d7001e01d4a1f400f801600140c08029003a016c16b818d031e14ac05085d3002a0ba40188041001e003457f8bc88083002c08582e905ae4fcc38c84c30f2e147c236897327960bcc3a64031a51206cc0c481f7085212f457f8ec715260d74086828a8053011c45b400b80160584032802900824f2a014c2e9001600c40b0802900de01d657f8223044a11fc6d2406f85ae0ba400e800b00de00c40b08065005205f405085d3002a4fcc38c944b09860e7c03a92bb013a4d4443484bd06c602f204ec095021a))) (q (ReplayFast.packedGroup 6 0x1c000879501da003408d801100760ba4a00800725de25dc0d980150802005e06d8132802b000c003878d05d20b5c0998117002a0ffc09a87cd0271005608c89fe8023001c3ca8001001a0ba407694010f1a033411b80b504f20904126897723320b9c01d801306ba057c3c2400d8002001c3ca8120800b000400387950016000400387950f1a00cc17481330b7e023c7be40038002001c3ca82e905ae000c002800d2896150c0b2810106b1003e00080070f2a0122006c2e9179d001600180b70002001c3ca82d7000a03b4a25900700ae04bc0b08001000e1e540768051007a0b5c2e987930f1a0ba402c800b001a100c20080db1209003608f80691f3a082a005c01d008d00160018001000e1e5416b807d0165000e00180070f2a003c04d400380020014003879501da0b5c001926d070203fc8a8834b22b5000e0008007046e0014001879501da0b5c06b853d042e01349f992bb0e3e0a5a002c001000e1e5417482d70a860c2411b8165048203c407f4001800e1e54005906105ae0ba42a192ef001a135c33793f30022005c08581810002001411e82a5002a01a200bd0af21520d34784401580160ba4003854300224bbc00684d70cde50043ca840304e62dca008c00b05d24bbc16b800d0032042c0c08001000e150c008807f002a040c29188c920be005c00180050266466483082a5007e004c20080db0e3e03d200ac2d700160ba4977800d09ae19bc9f980070a8600143ca81e90029005e16b82e90302042c000800b000e150c00892ef001a135c33793f3003201fc00287950a5e14844648103002b417c018804080234bbc006801703de07a40f6819920be0092005c0050136002c174801500460264013801105ae06340c780050239004600382e905ae100400881e0804f0b5c295818d000e1e5400282e90266000c0c780310052045c00984030802036c08f87312085008e002800b002a00c40858181000e1e4c3c6879505d20b5c01781e300f624940c781390132108401980270056016498f8103230606e4714852f00460d9c0418002805f0ba404c80150016060400280070f261e343ca82e905ae00cc01781170daa00d41ff847b044a0f2c01c803720c6422414e8efa807304ac125819c806b04cc01a8039006e05d4021824b17461da45c6404395061da453b4037806e0cac19b907e807300e48448efb069a41ea01cc1d11f0a168c7b84035826e08fc022402f800e1e343ca8033000a002c00a803100021e4c17482d7080207fc0998035005700ac134802f038a3bea01ac005026606fc0ef80730382079ca9282b301be081c01a40379dfe0ca477c4035811e3e1477d8f711dc6168c0f980448063001c17481eb03d2045c0098401037e367200ac00b000a001c17482d7013200540f482430806064a00ac0070f1a1e541748015013200cc0028133006a00ac018802e806b001c17482d7006a0ffc0fa9303004e417a01ac1930f9a009c9ca403185d2001c3ca801501320014099800b05ae072c0d18f7f1ee200c4200803907fe064c01381048063066c00380050016060416b8035080600dc018811c806f0e4c03080a320be0a440988036806b001417480070266068c0cd82d7080a064c0f08c03006202c4147403180020ba493c8731000614842b2824e805f43a4789834d21b900ae2df838f066e0ca4788400b800a001c3ca800b013604f400ac39500b5002e003878d005e00143ca82e9001600540368133005600c42df873f22a500c639f90ae805723d485240158016001c3c6802f000a1e541748133028a026413483370945002e00280070f2a0ba416b809b027a002c008c10b03022bfc0df93f3098607ac339851f0119002e00282d7000e1e5404d813d0ba60f2c5b94007801600ac00280110062001c04d813c800f00ac00382e9006200d400a8005026600040c080d705ae50042a19061054a4bbca17905f07c200bc070805504f21ee407740419bea37a4194834d1bda150c68c4035802200ac00381e9006a1adc020852300bd00d6003802b03d200c4008800500160ba416b80350a46070c22a8183009604f2020c0310022002c00a82e905ae083c0c182c100a602241d240358056060400380d70206004400082e905ae0172018c015005606040188035008208cc1258043266a2fd2021c04f0056001401a80430022001c06b82e905ae017c29188cd004e0162027c0350082092c11f802b000a010c01886ff0022005417481330302157416b811717364cd432382070b1e066c02f85c309fe209c4564041802a0c54015800505d204cc1038035046a001c0158005008600c416b82e9002a00fc00881810016122c90f873100f2148402f9335151d00d600a83a480630ba401580050266081c16b82e9002a001c015803f00220014005803102a600ac00282d705d20054003803f0086004438f8725243e49540e6852100be43a2018c035006100fe0008181000a035c83082a525de135c08b8019001a19ec0f488c90b3e148c0814035a4ae0d3491b40318062026c7c14031a802150c7a88f9505363db2008c01505d200ac00281330f12552c031820d0022021c01a80310126005401580050f12018c1068011006a00c4174954b0266081c91181d7074900d6043806305d2552c005803522ae45341958f30806b00ac3c480870022) (q (ReplayFast.packedGroup 3 0x144aa87c7001e004a002c00d00120004003879505d20b5c06b812f042e05840078011061204cc002800b034609845474013807a071400540118076055c06780e5003d00360048001000e1e5416b806d00fa4d242a580d7042e0312004c00d013600b4010800d00060004003879505d20b5c20181d90012006c0ca81e2801300240c9854301160714033400d8002001c3ca82e901da00440728001000e1e540768003046e0ba40068013016a035c12084d7025e058413b825c801b001c3ca8001001a046c17480150802078400b4015800e1e54000800d02360ba407694010032005497740198006000418b811c8023) (ReplayFast.packedGroup 0 0x16e00240018001000e1e5417482d7001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36164 : (runProg 6 (evenMask 217) (s36164,get4 s36164 0) p36164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h56 h62 h64 h76 h80 h84 h100 h103 h108 h120 h124 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36164 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,Z7084,(R u1 Z5 1)⟩,⟨Z696,Z4494,Z7665,Z696⟩,⟨(R u124 Z1446 124),(R (R Z5283 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2309 45),(R Z6338 u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z141,Z3651,Z7252,Z141⟩,⟨(R Z983 u84 84),(R (R Z4766 u62 62) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1594 93),Z5576,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6518,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3885,(R Z7398 u80 80),Z340⟩,⟨Z1165,(R (R (R Z4935 u62 62) u76 76) u126 126),Z1165,Z1165⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5852 u62 62) u126 126),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6759,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z491,Z4167,Z7503,Z491⟩,⟨Z1322,Z5115,Z1322,Z1322⟩,⟨(R u56 Z2050 56),Z6128,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3051,Z6851,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,Z7137,(R u65 Z29 65)⟩,⟨(R Z771 u80 80),(R Z4587 u100 100),Z7700,(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5444 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6402,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R Z7293 u80 80),(R u1 Z200 1)⟩,⟨(R u20 Z1001 20),Z4821,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),Z6578,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z361,(R Z4012 u100 100),(R Z7419 u80 80),Z361⟩,⟨Z1195,(R Z4980 u76 76),Z1195,Z1195⟩,⟨Z1953,Z5980,Z1953,Z1953⟩,⟨(R u56 Z2843 56),(R Z6780 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z518,Z4206,Z7540,Z518⟩,⟨Z1358,(R (R Z5146 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2136,(R Z6176 u80 80),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6909,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,Z7180,(R u65 Z62 65)⟩,⟨Z789,Z4671,Z7746,Z789⟩,⟨(R u29 Z1501 29),Z5494,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6438,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z273,Z3758,Z7321,Z273⟩,⟨(R u93 Z1082 93),Z4858,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u100 100),(R Z5666 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2590 49),Z6624,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z385,(R Z4070 u76 76),(R Z7441 u80 80),Z385⟩,⟨(R u20 Z1212 20),(R Z5011 u76 76),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1976,Z6016,Z1976,Z1976⟩,⟨(R u56 Z2859 56),Z6800,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z562 u76 76),Z4314,Z7583,(R Z562 u76 76)⟩,⟨Z1389,Z5208,Z1389,Z1389⟩,⟨(R Z2210 u44 44),Z6246,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7207,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4738 u76 76),Z7804,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z5537,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2455 64),Z6478,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z295,Z3847,Z7356,Z295⟩,⟨Z1134,(R Z4908 u76 76),Z1134,Z1134⟩,⟨Z1819,(R (R Z5741 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z6719,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z429,(R (R (R Z4116 u62 62) u76 76) u126 126),(R Z7466 u80 80),Z429⟩,⟨(R (R Z1250 u84 84) u120 120),Z5059,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z2032 39),Z6072,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2988 124),Z6826,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4415 u62 62) u126 126),Z7641,(R Z591 u44 44)⟩,⟨Z1410,(R Z5248 u100 100),Z1410,Z1410⟩,⟨Z2232,(R Z6302 u80 80),Z2232,Z2232⟩,⟨Z3372,(R Z7053 u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3434,Z7089,(R u1 Z16 1)⟩,⟨(R Z719 u80 80),Z4520,Z7676,(R Z719 u80 80)⟩,⟨(R u29 Z1469 29),Z5302,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6354,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u20 Z158 20),Z3671,Z7259,(R u20 Z158 20)⟩,⟨Z988,Z4773,Z988,Z988⟩,⟨(R u64 Z1624 64),Z5587,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2519 113),Z6528,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3980,(R Z7402 u80 80),(R Z349 u103 103)⟩,⟨Z1171,(R Z4957 u76 76),Z1171,Z1171⟩,⟨(R Z1920 u103 103),(R (R Z5868 u62 62) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u39 Z2801 39),(R Z6764 u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z503,(R (R Z4182 u62 62) u126 126),Z7513,Z503⟩,⟨Z1335,Z5122,Z1335,Z1335⟩,⟨(R (R Z2080 u103 103) u120 120),Z6136,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6857,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7148,(R u65 Z34 65)⟩,⟨Z776,Z4600,Z7708,Z776⟩,⟨(R u93 Z1489 93),Z5458,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6410,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3718,(R Z7297 u80 80),(R u65 Z233 65)⟩,⟨(R u20 Z1005 20),(R Z4828 u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5632,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z6586,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z4031,(R Z7425 u80 80),Z366⟩,⟨Z1199,(R (R (R Z4989 u62 62) u76 76) u126 126),Z1199,Z1199⟩,⟨Z1960,Z5988,Z1960,Z1960⟩,⟨(R u56 Z2847 56),(R Z6784 u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z533,Z4212,Z7544,Z533⟩,⟨Z1368,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1368,Z1368⟩,⟨(R u108 Z2164 108),Z6194,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3237,(R Z6935 u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R Z7188 u80 80),(R u65 Z66 65)⟩,⟨Z793,Z4691,Z7759,Z793⟩,⟨(R u29 Z1506 29),(R (R Z5508 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),Z6450,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z281,Z3763,Z7334,Z281⟩,⟨Z1108,(R (R (R Z4866 u62 62) u100 100) u126 126),Z1108,Z1108⟩,⟨Z1763,(R (R Z5678 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z6660,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,(R Z4075 u76 76),(R Z7447 u80 80),Z392⟩,⟨(R u56 Z1216 56),(R (R (R (R Z5019 u62 62) u76 76) u100 100) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1986 39),Z6036,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u113 Z2927 113),Z6809,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z568,Z4334,Z7599,Z568⟩,⟨Z1393,Z5223,Z1393,Z1393⟩,⟨(R Z2214 u44 44),Z6256,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7230,(R u1 Z104 1)⟩,⟨Z926,(R Z4744 u76 76),Z7833,Z926⟩,⟨(R u29 Z1566 29),(R Z5544 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6486,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z299,Z3852,Z7364,Z299⟩,⟨Z1140,(R Z4915 u76 76),Z1140,Z1140⟩,⟨Z1825,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2720 113),(R Z6733 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4124,(R Z7479 u80 80),(R u65 Z446 65)⟩,⟨Z1254,Z5066,Z1254,Z1254⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6086,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3018,Z6833,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4434,Z7647,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,Z5257,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6310 u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3378,Z7064,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7107,(R u65 Z21 65)⟩,⟨Z724,(R (R Z4547 u62 62) u126 126),Z7688,Z724⟩,⟨(R u29 Z1473 29),Z5420,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6366,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z163,Z3679,Z7266,Z163⟩,⟨(R u20 Z993 20),Z4783,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1637,Z5597,Z1637,Z1637⟩,⟨(R u49 Z2524 49),Z6540,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z353,Z3992,(R Z7407 u80 80),Z353⟩,⟨Z1177,(R Z4965 u76 76),Z1177,Z1177⟩,⟨Z1940,Z5962,Z1940,Z1940⟩,⟨(R (R Z2834 u103 103) u120 120),Z6769,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z507 u76 76),Z4188,Z7522,(R Z507 u76 76)⟩,⟨Z1345,Z5131,Z1345,Z1345⟩,⟨(R u45 Z2096 45),Z6148,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3093 124),Z6861,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,Z7163,(R u1 Z38 1)⟩,⟨Z781,(R (R Z4616 u62 62) u126 126),Z7725,Z781⟩,⟨(R u93 Z1493 93),(R Z5467 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6418,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z256,Z3724,(R Z7302 u80 80),Z256⟩,⟨(R u20 Z1009 20),Z4838,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1712,(R (R Z5645 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z6606,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z372,Z4047,(R Z7430 u80 80),Z372⟩,⟨Z1204,(R Z4997 u76 76),Z1204,Z1204⟩,⟨Z1967,Z5996,Z1967,Z1967⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6789 u80 80),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z550,Z4231,Z7559,Z550⟩,⟨Z1380,(R (R Z5163 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u108 Z2176 108),Z6210,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3260 u128 128),(R Z6941 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R Z7194 u80 80),(R u65 Z70 65)⟩,⟨Z797,(R (R Z4704 u62 62) u126 126),Z7772,Z797⟩,⟨(R u93 Z1529 93),Z5521,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z6458,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z286,Z3771,Z7341,Z286⟩,⟨Z1118,Z4884,Z1118,Z1118⟩,⟨(R u39 Z1783 39),(R (R Z5696 u62 62) u126 126),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2614 113),Z6668,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4086 u76 76),(R Z7453 u80 80),(R Z401 u80 80)⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z5041 u76 76),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u39 Z1998 39),Z6052,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2942,Z6814,Z2942,Z2942⟩⟩,⟨⟨Z576,(R (R Z4363 u62 62) u126 126),Z7623,Z576⟩,⟨Z1400,Z5230,Z1400,Z1400⟩,⟨(R u108 Z2219 108),Z6272,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3328,Z7004,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,Z7238,(R u65 Z118 65)⟩,⟨(R Z932 u84 84),Z4751,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5550 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6498,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3857,Z7371,(R u39 Z310 39)⟩,⟨Z1145,(R Z4922 u76 76),Z1145,Z1145⟩,⟨Z1834,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1834,Z1834⟩,⟨Z2779,(R Z6749 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z462,Z4138,Z7489,Z462⟩,⟨(R u93 Z1286 93),Z5072,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),(R Z6110 u80 80),(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨Z3025,Z6839,Z3025,Z3025⟩⟩,⟨⟨Z671,(R (R Z4462 u62 62) u126 126),Z7654,Z671⟩,⟨Z1419,Z5262,Z1419,Z1419⟩,⟨(R u45 Z2297 45),(R Z6318 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3393,(R Z7072 u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7113,(R u65 Z25 65)⟩,⟨Z747,(R (R (R Z4581 u62 62) u100 100) u126 126),Z7693,Z747⟩,⟨(R u29 Z1478 29),Z5430,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3684,Z7278,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z997 20),Z4808,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5607,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2530 49),Z6552,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z357,Z4003,(R Z7413 u80 80),Z357⟩,⟨Z1182,(R Z4974 u76 76),Z1182,Z1182⟩,⟨Z1947,(R Z5970 u80 80),Z1947,Z1947⟩,⟨(R (R Z2838 u103 103) u120 120),Z6774,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z511 u76 76),Z4200,Z7531,(R Z511 u76 76)⟩,⟨Z1354,Z5139,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6156,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6874,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,Z7176,(R u1 Z42 1)⟩,⟨Z785,(R (R Z4666 u62 62) u126 126),Z7739,Z785⟩,⟨(R u93 Z1497 93),Z5474,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6430,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z267,Z3738,Z7311,Z267⟩,⟨(R u29 Z1044 29),(R Z4849 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨(R u49 Z2579 49),Z6614,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z379,(R Z4052 u76 76),(R Z7436 u80 80),Z379⟩,⟨(R u56 (R u20 Z1208 20) 56),(R Z5005 u76 76),(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨Z1972,Z6008,Z1972,Z1972⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6794,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z557,(R (R Z4247 u62 62) u126 126),Z7576,Z557⟩,⟨Z1384,(R (R Z5181 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2187,(R Z6234 u80 80),Z2187,Z2187⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6948,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R Z7200 u80 80),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4733 u76 76),Z7785,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1552 u126 126),(R (R Z5530 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2420 109),Z6470,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z290,Z3826,Z7347,Z290⟩,⟨Z1124,(R (R Z4903 u62 62) u126 126),Z1124,Z1124⟩,⟨(R (R Z1813 u100 100) u103 103),Z5719,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2628,Z6682,Z2628,Z2628⟩⟩,⟨⟨Z406,(R Z4100 u76 76),(R Z7459 u80 80),Z406⟩,⟨Z1235,(R (R (R Z5049 u62 62) u76 76) u126 126),Z1235,Z1235⟩,⟨(R u39 Z2002 39),Z6062,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2975 124),Z6821,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z586,Z4379,Z7635,Z586⟩,⟨Z1406,Z5242,Z1406,Z1406⟩,⟨(R u108 Z2224 108),Z6280,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3339,Z7023,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,Z7245,(R u65 Z128 65)⟩,⟨(R u20 Z941 20),Z4757,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1590 93),Z5566,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z6510,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z329,Z3875,Z7383,Z329⟩,⟨Z1154,(R (R Z4927 u76 76) u100 100),Z1154,Z1154⟩,⟨Z1841,(R (R Z5809 u62 62) u126 126),Z1841,Z1841⟩,⟨(R (R Z2784 u120 120) u126 126),Z6754,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z478,(R Z4152 u100 100),Z7495,Z478⟩,⟨(R u93 Z1299 93),Z5108,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2044 56),Z6120,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3031 124),Z6844,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z692,Z4479,Z7658,Z692⟩,⟨(R u20 Z1427 20),(R Z5268 u100 100),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2302 45),(R Z6330 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3399,(R Z7077 u80 80),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,Z7085,(R u1 Z8 1)⟩,⟨Z714,(R (R Z4506 u62 62) u126 126),Z7673,Z714⟩,⟨(R u124 Z1452 124),(R (R Z5296 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2310 45),(R Z6342 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u20 Z149 20),Z3652,Z7253,(R u20 Z149 20)⟩,⟨(R Z984 u84 84),Z4767,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1595 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2516 113),Z6520,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z3888,(R Z7399 u80 80),Z343⟩,⟨Z1167,(R Z4936 u76 76),Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R (R Z5855 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6760,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z492,Z4168,Z7504,Z492⟩,⟨Z1323,Z5116,Z1323,Z1323⟩,⟨Z2071,Z6130,Z2071,Z2071⟩,⟨(R u124 Z3080 124),Z6852,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,Z7139,(R u65 Z30 65)⟩,⟨(R Z772 u80 80),Z4595,Z7701,(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6404,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R Z7294 u80 80),(R u65 Z221 65)⟩,⟨(R u20 Z1002 20),(R (R Z4824 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5618,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),Z6580,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z363,Z4016,(R Z7421 u80 80),Z363⟩,⟨Z1196,(R (R Z4981 u76 76) u100 100),Z1196,Z1196⟩,⟨Z1954,Z5982,Z1954,Z1954⟩,⟨(R u56 Z2844 56),(R Z6781 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z519,Z4207,Z7541,Z519⟩,⟨Z1359,Z5147,Z1359,Z1359⟩,⟨Z2156,Z6182,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6932 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,Z7182,(R u65 Z63 65)⟩,⟨Z790,(R (R Z4686 u62 62) u126 126),Z7754,Z790⟩,⟨(R u29 Z1502 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6440,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z275,Z3759,Z7327,Z275⟩,⟨Z1091,(R Z4859 u100 100),Z1091,Z1091⟩,⟨(R Z1760 u100 100),(R Z5667 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2591 49),Z6654,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z386,(R Z4071 u76 76),(R Z7442 u80 80),Z386⟩,⟨(R u20 Z1213 20),(R (R Z5014 u76 76) u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z1981 39),Z6020,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6801,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4316,Z7589,(R Z563 u76 76)⟩,⟨Z1390,Z5213,Z1390,Z1390⟩,⟨(R Z2211 u44 44),Z6248,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3318,Z6954,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,Z7218,(R u1 Z101 1)⟩,⟨Z883,(R Z4739 u76 76),Z7806,Z883⟩,⟨(R u29 Z1557 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2457 u44 44),Z6480,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z296,Z3848,Z7357,Z296⟩,⟨Z1135,(R Z4910 u76 76),Z1135,Z1135⟩,⟨Z1821,(R (R Z5745 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z6722,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4119 u76 76),(R Z7474 u80 80),(R u65 Z434 65)⟩,⟨(R Z1251 u120 120),Z5062,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6078,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2997 u126 126),Z6829,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4420,Z7643,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,Z5249,Z1411,Z1411⟩,⟨Z2235,(R Z6304 u80 80),Z2235,Z2235⟩,⟨Z3373,Z7054,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3436,Z7090,(R u1 Z18 1)⟩,⟨(R Z720 u80 80),Z4531,Z7678,(R Z720 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6358,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z159,Z3672,Z7260,Z159⟩,⟨(R u20 Z990 20),(R Z4774 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u64 Z1625 64),Z5589,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2521 113),Z6534,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3982,(R Z7403 u80 80),(R Z350 u103 103)⟩,⟨Z1172,(R Z4960 u76 76),Z1172,Z1172⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R u39 Z2807 39),Z6765,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z504,(R (R Z4183 u62 62) u126 126),Z7514,Z504⟩,⟨Z1336,(R (R Z5125 u62 62) u126 126),Z1336,Z1336⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6138,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z3087 124),Z6858,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨Z35,Z3503,Z7158,Z35⟩,⟨Z778,Z4603,Z7718,Z778⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6412,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R Z7298 u80 80),(R u65 Z239 65)⟩,⟨(R u20 Z1006 20),Z4831,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5636 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z6588,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z367,(R (R Z4042 u62 62) u126 126),(R Z7426 u80 80),Z367⟩,⟨Z1200,(R Z4990 u76 76),Z1200,Z1200⟩,⟨Z1962,Z5990,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6785 u80 80),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z534,(R Z4215 u100 100),Z7552,Z534⟩,⟨Z1369,(R Z5156 u100 100),Z1369,Z1369⟩,⟨(R u108 Z2166 108),Z6200,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3255,(R Z6936 u80 80),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R Z7191 u80 80),(R u65 Z67 65)⟩,⟨Z794,(R (R Z4701 u62 62) u126 126),Z7761,Z794⟩,⟨(R u29 Z1508 29),(R Z5511 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z6452,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z282,Z3764,Z7335,Z282⟩,⟨Z1111,(R Z4867 u100 100),Z1111,Z1111⟩,⟨(R u39 Z1770 39),Z5687,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2605 113),Z6662,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z395,(R Z4076 u76 76),(R Z7448 u80 80),Z395⟩,⟨(R u56 Z1217 56),(R (R Z5020 u76 76) u100 100),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u39 Z1987 39),(R Z6042 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2933 113),Z6810,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z570,Z4336,Z7600,Z570⟩,⟨Z1394,Z5224,Z1394,Z1394⟩,⟨Z2215,Z6258,Z2215,Z2215⟩,⟨Z3323,Z6978,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7232,(R u65 Z115 65)⟩,⟨Z927,(R Z4746 u76 76),Z7835,Z927⟩,⟨(R u29 Z1567 29),(R Z5545 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2503 49),Z6488,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z300,Z3854,Z7365,Z300⟩,⟨Z1142,(R Z4916 u76 76),Z1142,Z1142⟩,⟨Z1828,(R Z5760 u100 100),Z1828,Z1828⟩,⟨(R u113 Z2726 113),Z6736,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R Z7481 u80 80),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),Z5067,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2037 39),Z6088,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z3020 u60 60),Z6834,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4442,Z7648,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1415 20),(R Z5258 u100 100),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6312 u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3382,(R Z7068 u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,Z7108,(R u65 Z22 65)⟩,⟨Z729,(R (R Z4548 u62 62) u126 126),Z7689,Z729⟩,⟨(R u29 Z1474 29),(R Z5421 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6367,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3680,Z7267,(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z994 20),Z4799,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1643,Z5601,Z1643,Z1643⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z354,Z3994,(R Z7409 u80 80),Z354⟩,⟨Z1179,(R Z4968 u76 76),Z1179,Z1179⟩,⟨Z1943,Z5964,Z1943,Z1943⟩,⟨(R Z2835 u120 120),Z6770,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z508 u76 76),Z4194,Z7523,(R Z508 u76 76)⟩,⟨Z1347,Z5132,Z1347,Z1347⟩,⟨(R u109 Z2110 109),Z6150,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6869,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,Z7165,(R u1 Z39 1)⟩,⟨Z782,Z4619,Z7733,Z782⟩,⟨(R u93 Z1494 93),(R Z5468 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6420,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z261,Z3733,(R Z7303 u80 80),Z261⟩,⟨(R u20 Z1010 20),(R Z4839 u100 100),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1723,(R (R Z5652 u62 62) u126 126),Z1723,Z1723⟩,⟨Z2574,Z6608,Z2574,Z2574⟩⟩,⟨⟨Z375,Z4048,(R Z7432 u80 80),Z375⟩,⟨(R u56 Z1205 56),(R (R (R Z5000 u62 62) u76 76) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1968,Z5998,Z1968,Z1968⟩,⟨(R u56 Z2852 56),(R Z6790 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z551,Z4232,Z7567,Z551⟩,⟨Z1381,Z5172,Z1381,Z1381⟩,⟨(R u108 Z2177 108),Z6212,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3261 u128 128),(R Z6942 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,(R Z7196 u80 80),(R u65 Z71 65)⟩,⟨Z798,(R (R Z4730 u62 62) u126 126),Z7774,Z798⟩,⟨(R u93 Z1531 93),(R Z5522 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6460,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z287,Z3773,Z7343,Z287⟩,⟨Z1119,(R (R Z4892 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1789,(R (R Z5700 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4087 u76 76),(R Z7455 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1221 56),(R Z5042 u76 76),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u39 Z1999 39),Z6054,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2946,Z6818,Z2946,Z2946⟩⟩,⟨⟨Z577,(R (R Z4364 u62 62) u126 126),Z7625,Z577⟩,⟨Z1402,(R (R Z5233 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u108 Z2220 108),Z6274,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3333,Z7010,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,Z7239,(R u65 Z125 65)⟩,⟨(R Z933 u84 84),Z4754,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1581 93),Z5552,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6500,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3861,Z7372,(R u39 Z320 39)⟩,⟨Z1146,(R Z4923 u76 76),Z1146,Z1146⟩,⟨Z1837,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1837,Z1837⟩,⟨(R (R Z2781 u120 120) u126 126),Z6750,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z471,Z4140,Z7490,Z471⟩,⟨(R u93 Z1287 93),Z5097,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,(R Z6112 u80 80),Z2041,Z2041⟩,⟨(R u124 Z3026 124),Z6840,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z682,(R (R Z4463 u62 62) u126 126),Z7655,Z682⟩,⟨(R u20 Z1421 20),Z5263,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2298 45),(R Z6320 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3394,(R Z7073 u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z7124,(R u65 Z26 65)⟩,⟨Z748,(R (R (R Z4582 u62 62) u100 100) u126 126),Z7695,Z748⟩,⟨(R u29 Z1479 29),Z5436,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2324 109),Z6382,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3686,Z7279,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z998 20),(R (R Z4811 u62 62) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5610 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2531 49),Z6554,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z358,Z4008,(R Z7415 u80 80),Z358⟩,⟨Z1184,(R (R (R Z4977 u62 62) u76 76) u126 126),Z1184,Z1184⟩,⟨Z1948,(R Z5972 u80 80),Z1948,Z1948⟩,⟨(R Z2839 u103 103),Z6775,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z512,Z4202,Z7533,Z512⟩,⟨Z1355,Z5141,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z6164,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6876,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3534,Z7177,(R u1 Z43 1)⟩,⟨Z786,(R (R Z4667 u62 62) u126 126),Z7742,Z786⟩,⟨(R u93 Z1498 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6432,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z268,Z3739,Z7312,Z268⟩,⟨(R u93 Z1070 93),Z4852,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,(R (R Z5661 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z6616,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z380,(R Z4055 u76 76),(R Z7438 u80 80),Z380⟩,⟨Z1209,(R Z5006 u76 76),Z1209,Z1209⟩,⟨Z1973,Z6010,Z1973,Z1973⟩,⟨(R u56 Z2856 56),Z6795,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4248 u62 62) u126 126),Z7578,(R Z559 u76 76)⟩,⟨Z1385,(R (R Z5185 u62 62) u126 126),Z1385,Z1385⟩,⟨Z2189,(R Z6236 u80 80),Z2189,Z2189⟩,⟨(R u64 Z3274 64),Z6949,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,Z7203,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4734 u76 76),Z7787,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6472,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z291,Z3830,Z7349,Z291⟩,⟨Z1125,(R Z4904 u76 76),Z1125,Z1125⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5723 u62 62) u126 126),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u56 (R u20 Z2647 20) 56),Z6684,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4102 u76 76),(R Z7462 u80 80),(R u1 Z408 1)⟩,⟨Z1241,(R Z5050 u76 76),Z1241,Z1241⟩,⟨(R u39 Z2003 39),Z6066,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2976 124),Z6823,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4382 u100 100),Z7637,(R Z587 u44 44)⟩,⟨Z1407,(R (R Z5245 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u108 Z2225 108),(R Z6294 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3351,Z7027,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,Z7248,(R u65 Z129 65)⟩,⟨Z962,(R Z4758 u100 100),Z962,Z962⟩,⟨(R u93 Z1591 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z6512,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z331,Z3881,Z7384,Z331⟩,⟨Z1155,(R Z4928 u76 76),Z1155,Z1155⟩,⟨(R Z1842 u44 44),(R (R Z5816 u62 62) u126 126),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2785 u126 126),Z6755,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z482,Z4155,Z7496,Z482⟩,⟨Z1304,Z5109,Z1304,Z1304⟩,⟨Z2045,Z6122,Z2045,Z2045⟩,⟨(R u124 Z3032 124),Z6846,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z693,Z4486,Z7661,Z693⟩,⟨(R u20 Z1430 20),(R Z5271 u100 100),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2303 45),(R Z6332 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3403,(R Z7078 u80 80),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3432,Z7086,(R u1 Z12 1)⟩,⟨Z715,(R (R Z4507 u62 62) u126 126),Z7674,Z715⟩,⟨(R (R Z1460 u76 76) u84 84),Z5298,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2312 45),(R Z6344 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u20 Z155 20),Z3653,Z7255,(R u20 Z155 20)⟩,⟨(R Z985 u84 84),Z4770,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1606,Z5580,Z1606,Z1606⟩,⟨(R u113 Z2517 113),Z6524,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z347,(R Z3975 u76 76),(R Z7400 u80 80),Z347⟩,⟨Z1169,(R Z4955 u76 76),Z1169,Z1169⟩,⟨(R u109 Z1906 109),Z5856,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2796 56),Z6761,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z495,Z4170,Z7506,Z495⟩,⟨Z1327,(R Z5117 u100 100),Z1327,Z1327⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6132,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6853,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,Z7140,(R u65 Z31 65)⟩,⟨(R Z773 u80 80),Z4596,Z7706,(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),Z5455,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6406,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3712,(R Z7295 u80 80),(R u65 Z227 65)⟩,⟨(R u20 Z1003 20),Z4825,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5620,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),Z6582,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z364,Z4027,(R Z7423 u80 80),Z364⟩,⟨Z1197,(R Z4985 u76 76),Z1197,Z1197⟩,⟨Z1956,Z5984,Z1956,Z1956⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6782 u80 80),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z522,Z4208,Z7542,Z522⟩,⟨Z1360,(R Z5148 u100 100),Z1360,Z1360⟩,⟨(R Z2157 u44 44),Z6186,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3211,(R Z6933 u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,Z7183,(R u65 Z64 65)⟩,⟨Z791,(R (R Z4687 u62 62) u126 126),Z7755,Z791⟩,⟨(R u29 Z1503 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),Z6442,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z276,Z3760,Z7332,Z276⟩,⟨Z1095,(R Z4862 u100 100),Z1095,Z1095⟩,⟨(R Z1761 u100 100),(R (R (R Z5670 u62 62) u100 100) u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2602 113),Z6656,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z389,(R Z4072 u76 76),(R Z7444 u80 80),Z389⟩,⟨(R u56 (R u20 Z1214 20) 56),(R (R Z5015 u76 76) u100 100),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u39 Z1983 39),Z6024,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2863 56),Z6806,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z566,Z4324,Z7591,Z566⟩,⟨Z1391,Z5217,Z1391,Z1391⟩,⟨(R Z2212 u44 44),Z6250,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,Z6971,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,Z7227,(R u1 Z102 1)⟩,⟨(R u20 Z894 20),(R Z4740 u76 76),Z7808,(R u20 Z894 20)⟩,⟨(R u29 Z1564 29),Z5541,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2466 108),Z6482,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z297,Z3849,Z7358,Z297⟩,⟨Z1136,(R (R Z4911 u76 76) u100 100),Z1136,Z1136⟩,⟨Z1822,(R (R Z5752 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z6726,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4122,(R Z7475 u80 80),(R u65 Z440 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5063 u100 100),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u39 Z2034 39),Z6080,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2999,Z6830,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4422,Z7644,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z5253,Z1412,Z1412⟩,⟨Z2241,(R Z6306 u80 80),Z2241,Z2241⟩,⟨Z3375,Z7055,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,Z7091,(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z4535,Z7679,(R Z721 u80 80)⟩,⟨(R u29 Z1471 29),Z5306,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),Z6362,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3674,Z7261,(R u20 Z160 20)⟩,⟨(R u20 Z991 20),Z4779,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u64 Z1626 64),Z5593,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2522,Z6536,Z2522,Z2522⟩⟩,⟨⟨(R Z351 u103 103),Z3983,(R Z7405 u80 80),(R Z351 u103 103)⟩,⟨Z1173,(R Z4961 u76 76),Z1173,Z1173⟩,⟨Z1936,Z5958,Z1936,Z1936⟩,⟨Z2828,Z6767,Z2828,Z2828⟩⟩,⟨⟨Z505,(R (R Z4184 u62 62) u126 126),Z7516,Z505⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨Z2083,Z6140,Z2083,Z2083⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6859,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,Z7159,(R u1 Z36 1)⟩,⟨Z779,(R (R Z4614 u62 62) u126 126),Z7719,Z779⟩,⟨(R u93 Z1491 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6414,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z244,Z3721,(R Z7299 u80 80),Z244⟩,⟨(R u20 Z1007 20),Z4833,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5638,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z6592,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z369,(R (R Z4043 u62 62) u126 126),(R Z7428 u80 80),Z369⟩,⟨Z1201,(R Z4991 u76 76),Z1201,Z1201⟩,⟨Z1963,Z5992,Z1963,Z1963⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z6787 u80 80),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z536,Z4219,Z7553,Z536⟩,⟨Z1370,Z5158,Z1370,Z1370⟩,⟨Z2171,Z6202,Z2171,Z2171⟩,⟨(R Z3258 u128 128),(R Z6938 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R Z7192 u80 80),(R u65 Z68 65)⟩,⟨Z795,(R (R Z4702 u62 62) u126 126),Z7770,Z795⟩,⟨(R u93 Z1527 93),Z5516,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6454,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z284,Z3765,Z7337,Z284⟩,⟨Z1114,Z4871,Z1114,Z1114⟩,⟨Z1774,(R (R Z5691 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2612 113),Z6664,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z398,(R Z4080 u76 76),(R Z7449 u80 80),Z398⟩,⟨(R u20 Z1218 20),(R (R (R Z5027 u62 62) u76 76) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z1990 39),Z6046,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2934 113),Z6812,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z571,Z4350,Z7606,Z571⟩,⟨Z1395,(R Z5225 u100 100),Z1395,Z1395⟩,⟨(R u108 Z2217 108),Z6260,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3325,Z6987,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7233,(R u65 Z116 65)⟩,⟨(R Z930 u84 84),(R (R (R Z4749 u62 62) u76 76) u126 126),Z7844,(R Z930 u84 84)⟩,⟨(R u29 Z1568 29),(R Z5546 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z6494,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z308,Z3855,Z7366,Z308⟩,⟨Z1143,(R (R (R Z4919 u62 62) u76 76) u126 126),Z1143,Z1143⟩,⟨Z1830,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1830,Z1830⟩,⟨Z2734,Z6742,Z2734,Z2734⟩⟩,⟨⟨Z455,Z4132,(R Z7484 u80 80),Z455⟩,⟨(R u29 Z1260 29),Z5068,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6106,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z3021 u60 60),Z6835,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4446,Z7650,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1416,Z5259,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6314 u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3385,(R Z7070 u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7109,(R u65 Z23 65)⟩,⟨Z745,(R Z4556 u100 100),Z7691,Z745⟩,⟨(R u29 Z1476 29),Z5426,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3682,Z7268,(R (R Z189 u76 76) u100 100)⟩,⟨(R u20 Z995 20),Z4802,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1653 u80 80),Z5603,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2527 49),Z6548,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z355,Z3995,(R Z7411 u80 80),Z355⟩,⟨Z1180,(R (R Z4969 u76 76) u100 100),Z1180,Z1180⟩,⟨Z1945,Z5966,Z1945,Z1945⟩,⟨(R (R Z2836 u103 103) u120 120),Z6771,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z509 u76 76),Z4196,Z7525,(R Z509 u76 76)⟩,⟨Z1348,(R (R Z5136 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u109 Z2115 109),Z6152,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6870,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3530,(R Z7173 u80 80),(R u1 Z40 1)⟩,⟨Z783,Z4620,Z7736,Z783⟩,⟨(R u93 Z1495 93),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6426,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z262,Z3735,(R Z7305 u80 80),Z262⟩,⟨(R u20 Z1015 20),Z4844,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1729,(R Z5653 u100 100),Z1729,Z1729⟩,⟨Z2575,Z6610,Z2575,Z2575⟩⟩,⟨⟨Z377,(R Z4050 u76 76),(R Z7434 u80 80),Z377⟩,⟨(R u20 Z1206 20),(R Z5001 u76 76),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1969,Z6000,Z1969,Z1969⟩,⟨(R u56 Z2853 56),(R Z6791 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z555,Z4234,Z7570,Z555⟩,⟨Z1382,(R (R Z5176 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u108 Z2178 108),Z6214,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3263,(R Z6944 u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3578,(R Z7197 u80 80),Z88⟩,⟨Z803,(R (R Z4731 u62 62) u126 126),Z7782,Z803⟩,⟨(R u93 Z1532 93),Z5526,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z6462,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z288,Z3774,Z7344,Z288⟩,⟨Z1121,(R (R Z4896 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1811,(R (R Z5707 u62 62) u126 126),Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4088 u76 76),(R Z7456 u80 80),(R Z404 u80 80)⟩,⟨Z1229,(R (R (R Z5045 u62 62) u76 76) u126 126),Z1229,Z1229⟩,⟨(R u39 Z2000 39),Z6056,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6819,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z579,Z4370,Z7633,Z579⟩,⟨Z1403,Z5234,Z1403,Z1403⟩,⟨(R u108 Z2222 108),Z6276,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3335,Z7011,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z7240,(R u65 Z126 65)⟩,⟨Z934,Z4755,Z934,Z934⟩,⟨(R u93 Z1582 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z6502,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z321,Z3866,Z7373,Z321⟩,⟨Z1147,(R Z4924 u76 76),Z1147,Z1147⟩,⟨(R Z1839 u44 44),(R (R Z5800 u62 62) u126 126),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6752,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z472,Z4144,Z7492,Z472⟩,⟨(R u93 Z1292 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2042 56),Z6114,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3029 124),Z6842,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z688,Z4466,Z7656,Z688⟩,⟨(R u20 Z1424 20),(R (R Z5266 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2299 45),(R Z6326 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3395,(R Z7074 u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,Z7131,(R u65 Z27 65)⟩,⟨Z750,(R (R (R Z4583 u62 62) u100 100) u126 126),Z7697,Z750⟩,⟨(R u29 Z1483 29),Z5438,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2325 109),Z6386,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3688,Z7281,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z999 20),Z4815,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5611 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2532 49),Z6556,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z359,(R Z4010 u100 100),(R Z7417 u80 80),Z359⟩,⟨Z1190,(R Z4978 u76 76),Z1190,Z1190⟩,⟨Z1950,Z5974,Z1950,Z1950⟩,⟨(R u56 Z2841 56),Z6777,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z513,Z4203,Z7534,Z513⟩,⟨Z1356,Z5142,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z6170,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6886 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,Z7178,(R u1 Z44 1)⟩,⟨Z787,(R (R Z4668 u62 62) u126 126),Z7743,Z787⟩,⟨(R u93 Z1499 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z6434,Z2382,Z2382⟩⟩,⟨⟨Z269,Z3741,Z7315,Z269⟩,⟨(R u93 Z1076 93),Z4854,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,Z5662,Z1755,Z1755⟩,⟨(R u49 Z2587 49),Z6618,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z382,(R Z4056 u76 76),(R Z7439 u80 80),Z382⟩,⟨(R u56 Z1210 56),(R Z5007 u76 76),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1974,Z6012,Z1974,Z1974⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6797,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4251,Z7580,(R Z560 u76 76)⟩,⟨Z1386,Z5186,Z1386,Z1386⟩,⟨Z2203,Z6238,Z2203,Z2203⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6950,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z7204,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4736 u76 76),Z7789,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5533,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),Z6474,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z293,Z3842,Z7353,Z293⟩,⟨Z1132,(R Z4906 u76 76),Z1132,Z1132⟩,⟨(R Z1815 u100 100),Z5732,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z6714,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4114 u62 62) u76 76) u126 126),(R Z7463 u80 80),(R u1 Z414 1)⟩,⟨(R Z1248 u84 84),(R (R (R Z5056 u62 62) u76 76) u126 126),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2030,Z6068,Z2030,Z2030⟩,⟨(R u124 Z2986 124),Z6824,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z588 u44 44),Z4396,Z7638,(R Z588 u44 44)⟩,⟨Z1408,Z5246,Z1408,Z1408⟩,⟨Z2229,(R Z6298 u80 80),Z2229,Z2229⟩,⟨Z3352,Z7029,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,Z7249,(R u65 Z130 65)⟩,⟨Z979,Z4761,Z979,Z979⟩,⟨(R u93 Z1592 93),Z5571,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),Z6514,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z332,Z3883,Z7386,Z332⟩,⟨Z1158,(R Z4931 u76 76),Z1158,Z1158⟩,⟨(R Z1844 u44 44),(R (R Z5841 u62 62) u126 126),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6756,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z483,Z4156,Z7501,Z483⟩,⟨Z1307,Z5110,Z1307,Z1307⟩,⟨(R u56 Z2046 56),Z6124,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3034 124),Z6848,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z694,Z4488,Z7662,Z694⟩,⟨Z1440,(R (R (R Z5275 u62 62) u100 100) u126 126),Z1440,Z1440⟩,⟨(R u45 Z2305 45),(R Z6334 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3417,(R Z7080 u80 80),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3433,Z7087,(R u1 Z14 1)⟩,⟨(R Z718 u80 80),Z4511,Z7675,(R Z718 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5301 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u20 Z157 20),Z3656,Z7257,(R u20 Z157 20)⟩,⟨(R Z986 u84 84),Z4772,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1623,(R (R Z5586 u62 62) u126 126),Z1623,Z1623⟩,⟨(R u113 Z2518 113),Z6526,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z3976 u76 76),(R Z7401 u80 80),(R Z348 u103 103)⟩,⟨Z1170,(R (R Z4956 u76 76) u100 100),Z1170,Z1170⟩,⟨(R u109 Z1917 109),(R (R Z5862 u62 62) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6762,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z502,Z4171,Z7507,Z502⟩,⟨Z1328,Z5121,Z1328,Z1328⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6134,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z3082 124),Z6854,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,Z7147,(R u65 Z32 65)⟩,⟨(R Z774 u80 80),Z4599,Z7707,(R Z774 u80 80)⟩,⟨(R u93 Z1488 93),Z5457,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6408,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,(R Z7296 u80 80),(R u65 Z232 65)⟩,⟨(R u20 Z1004 20),Z4827,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5623 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6584,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,Z4028,(R Z7424 u80 80),Z365⟩,⟨Z1198,(R Z4986 u76 76),Z1198,Z1198⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R u56 Z2846 56),(R Z6783 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z531,Z4211,Z7543,Z531⟩,⟨Z1362,(R Z5150 u100 100),Z1362,Z1362⟩,⟨(R Z2158 u44 44),Z6190,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 Z3216 64),(R Z6934 u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3543,Z7184,(R u65 Z65 65)⟩,⟨Z792,(R (R Z4688 u62 62) u126 126),Z7757,Z792⟩,⟨(R u29 Z1505 29),Z5502,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6444,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z277,Z3761,Z7333,Z277⟩,⟨Z1107,(R Z4863 u100 100),Z1107,Z1107⟩,⟨(R Z1762 u100 100),Z5674,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2603 113),Z6658,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,(R Z4074 u76 76),(R Z7445 u80 80),Z391⟩,⟨Z1215,(R (R Z5016 u76 76) u100 100),Z1215,Z1215⟩,⟨(R u39 Z1984 39),Z6030,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2895 49),Z6807,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z567,Z4326,Z7592,Z567⟩,⟨Z1392,(R (R Z5220 u62 62) u126 126),Z1392,Z1392⟩,⟨(R Z2213 u44 44),Z6254,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3320,Z6973,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,Z7228,(R u1 Z103 1)⟩,⟨Z908,(R (R Z4741 u76 76) u100 100),Z7810,Z908⟩,⟨(R u29 Z1565 29),(R Z5542 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2472 108),Z6484,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z298,Z3850,Z7362,Z298⟩,⟨Z1137,(R Z4914 u76 76),Z1137,Z1137⟩,⟨Z1824,(R Z5756 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z6731,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4123,(R Z7477 u80 80),(R u65 Z441 65)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5064,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z2035 39),Z6082,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3011,Z6831,Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4424,Z7646,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1413,(R (R Z5256 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u108 Z2269 108),(R Z6308 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3376,Z7059,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,Z7099,(R u65 Z20 65)⟩,⟨Z722,(R (R Z4546 u62 62) u126 126),Z7680,Z722⟩,⟨(R u29 Z1472 29),(R (R Z5312 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z6365,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3675,Z7263,(R u20 Z161 20)⟩,⟨(R u20 Z992 20),(R (R Z4782 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1627,(R (R Z5596 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u49 Z2523 49),Z6538,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3984,(R Z7406 u80 80),(R Z352 u103 103)⟩,⟨Z1175,(R (R (R Z4964 u62 62) u76 76) u126 126),Z1175,Z1175⟩,⟨Z1937,Z5960,Z1937,Z1937⟩,⟨Z2831,Z6768,Z2831,Z2831⟩⟩,⟨⟨(R Z506 u76 76),Z4187,Z7517,(R Z506 u76 76)⟩,⟨Z1344,Z5129,Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z6146,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6860,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3508,Z7161,(R u1 Z37 1)⟩,⟨Z780,(R (R Z4615 u62 62) u126 126),Z7723,Z780⟩,⟨(R u93 Z1492 93),(R Z5464 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z6416,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3722,(R Z7301 u80 80),Z247⟩,⟨(R u20 Z1008 20),(R (R Z4836 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5641 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6596,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z370,(R (R Z4044 u62 62) u126 126),(R Z7429 u80 80),Z370⟩,⟨(R u20 Z1202 20),(R (R Z4992 u76 76) u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1966,Z5994,Z1966,Z1966⟩,⟨(R u56 Z2850 56),(R Z6788 u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z537,Z4220,Z7557,Z537⟩,⟨Z1374,Z5160,Z1374,Z1374⟩,⟨(R u108 Z2175 108),Z6204,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3259 u128 128),(R Z6940 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R Z7193 u80 80),(R u65 Z69 65)⟩,⟨Z796,(R (R Z4703 u62 62) u126 126),Z7771,Z796⟩,⟨(R u93 Z1528 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6456,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z285,Z3767,Z7339,Z285⟩,⟨Z1117,(R (R Z4874 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u39 Z1782 39),Z5693,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2613 113),Z6666,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4084 u76 76) u100 100),(R Z7451 u80 80),(R Z400 u80 80)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R (R (R Z5040 u62 62) u76 76) u126 126),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u39 Z1996 39),Z6050,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2939 113),Z6813,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z573,(R (R Z4362 u62 62) u126 126),Z7618,Z573⟩,⟨Z1396,Z5229,Z1396,Z1396⟩,⟨(R u108 Z2218 108),Z6270,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3326,Z6996,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7234,(R u65 Z117 65)⟩,⟨(R Z931 u84 84),(R Z4750 u76 76),Z7846,(R Z931 u84 84)⟩,⟨(R u29 Z1569 29),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z6496,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3856,Z7368,(R u39 Z309 39)⟩,⟨Z1144,(R Z4920 u76 76),Z1144,Z1144⟩,⟨Z1831,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1831,Z1831⟩,⟨(R u56 Z2750 56),Z6748,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z459,Z4136,(R Z7486 u80 80),Z459⟩,⟨(R u93 Z1281 93),(R (R Z5071 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2039 39),Z6108,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3023 u60 60),Z6836,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4450,Z7652,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1418 20),Z5261,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6316 u80 80),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3392,(R Z7071 u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7112,(R u65 Z24 65)⟩,⟨Z746,(R Z4564 u100 100),Z7692,Z746⟩,⟨(R u29 Z1477 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6370,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3683,Z7270,(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z996 20),(R Z4803 u100 100),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1654 u128 128),(R (R Z5606 u62 62) u126 126),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2528 49),Z6550,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z356,Z3996,(R Z7412 u80 80),Z356⟩,⟨Z1181,(R Z4973 u76 76),Z1181,Z1181⟩,⟨Z1946,Z5968,Z1946,Z1946⟩,⟨(R (R Z2837 u103 103) u120 120),Z6773,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z510,Z4198,Z7526,Z510⟩,⟨Z1350,(R Z5138 u100 100),Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z6154,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6872,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,Z7175,(R u1 Z41 1)⟩,⟨Z784,Z4650,Z7737,Z784⟩,⟨(R u93 Z1496 93),(R Z5472 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6428,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z263,Z3737,Z7308,Z263⟩,⟨Z1042,(R (R Z4847 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1730,Z5657,Z1730,Z1730⟩,⟨(R u49 Z2578 49),Z6612,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z378,(R Z4051 u76 76),(R Z7435 u80 80),Z378⟩,⟨(R u20 Z1207 20),(R (R Z5002 u76 76) u100 100),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1971,Z6006,Z1971,Z1971⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6793,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z556,(R (R Z4246 u62 62) u126 126),Z7572,Z556⟩,⟨Z1383,Z5177,Z1383,Z1383⟩,⟨Z2182,Z6220,Z2182,Z2182⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6947,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R Z7198 u80 80),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4732 u62 62) u126 126),Z7783,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z5527,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z6464,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z289,Z3823,Z7345,Z289⟩,⟨Z1122,Z4897,Z1122,Z1122⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5715 u62 62) u100 100) u126 126),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),Z6678,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4096 u76 76),(R Z7457 u80 80),(R Z405 u80 80)⟩,⟨Z1230,(R Z5046 u76 76),Z1230,Z1230⟩,⟨(R u39 Z2001 39),Z6058,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2970 u60 60),Z6820,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z582,Z4378,Z7634,Z582⟩,⟨Z1405,Z5235,Z1405,Z1405⟩,⟨(R u108 Z2223 108),Z6278,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3337,Z7022,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,Z7243,(R u65 Z127 65)⟩,⟨Z936,Z4756,Z936,Z936⟩,⟨(R u93 Z1583 93),Z5558,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2510 113),Z6504,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z328,Z3868,Z7375,Z328⟩,⟨Z1148,(R Z4926 u76 76),Z1148,Z1148⟩,⟨(R Z1840 u44 44),(R (R Z5805 u62 62) u126 126),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2783 u120 120),Z6753,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z475,Z4148,Z7493,Z475⟩,⟨(R u93 Z1293 93),Z5104,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2043,Z6118,Z2043,Z2043⟩,⟨(R u124 Z3030 124),Z6843,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z689,Z4471,Z7657,Z689⟩,⟨Z1425,Z5267,Z1425,Z1425⟩,⟨(R u45 Z2300 45),(R Z6328 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3397,(R Z7076 u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,Z7132,(R u65 Z28 65)⟩,⟨Z767,(R (R (R Z4584 u62 62) u100 100) u126 126),Z7699,Z767⟩,⟨(R u93 Z1484 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6394,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,Z7285,(R u1 Z195 1)⟩,⟨(R u20 Z1000 20),(R Z4816 u100 100),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5612 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2549 113),Z6572,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z360,(R Z4011 u100 100),(R Z7418 u80 80),Z360⟩,⟨Z1193,(R Z4979 u76 76),Z1193,Z1193⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6779 u80 80),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z516,Z4204,Z7535,Z516⟩,⟨Z1357,Z5143,Z1357,Z1357⟩,⟨Z2133,(R Z6174 u80 80),Z2133,Z2133⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6887,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,Z7179,(R u1 Z45 1)⟩,⟨Z788,Z4670,Z7744,Z788⟩,⟨Z1500,Z5493,Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z6436,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z270,Z3756,Z7320,Z270⟩,⟨(R u93 Z1077 93),(R (R Z4857 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,(R Z5663 u100 100),Z1756,Z1756⟩,⟨(R u49 Z2589 49),Z6620,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z383,(R Z4062 u76 76),(R Z7440 u80 80),Z383⟩,⟨(R u56 Z1211 56),(R (R (R Z5010 u62 62) u76 76) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1975,Z6014,Z1975,Z1975⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6798,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4252,Z7582,(R Z561 u76 76)⟩,⟨Z1388,(R (R Z5192 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2209,Z6242,Z2209,Z2209⟩,⟨(R u64 (R (R Z3287 u60 60) u62 62) 64),Z6951,(R u64 (R (R Z3287 u60 60) u62 62) 64),(R u64 (R (R Z3287 u60 60) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,Z7206,(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4737 u76 76),Z7803,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5535,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6476,Z2435,Z2435⟩⟩,⟨⟨Z294,Z3845,Z7354,Z294⟩,⟨Z1133,(R Z4907 u76 76),Z1133,Z1133⟩,⟨(R Z1817 u103 103),(R (R Z5736 u62 62) u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2681,(R Z6716 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4115 u62 62) u76 76) u126 126),(R Z7464 u80 80),(R u1 Z415 1)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5058,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z2031 39),Z6070,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2987 124),Z6825,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4414 u62 62) u126 126),Z7639,(R Z590 u44 44)⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨Z2231,(R Z6300 u80 80),Z2231,Z2231⟩,⟨Z3359,Z7039,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3649,Z7251,Z139⟩,⟨Z980,Z4763,Z980,Z980⟩,⟨(R u93 Z1593 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z6516,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z334,Z3884,Z7390,Z334⟩,⟨Z1160,(R Z4932 u76 76),Z1160,Z1160⟩,⟨Z1871,(R (R Z5845 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2787,Z6758,Z2787,Z2787⟩⟩,⟨⟨Z485,Z4164,Z7502,Z485⟩,⟨Z1321,(R (R Z5113 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u56 Z2049 56),Z6126,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3044,Z6850,Z3044,Z3044⟩⟩,⟨⟨Z695,Z4492,Z7663,Z695⟩,⟨(R u124 Z1443 124),Z5279,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2306 45),(R Z6336 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3420,Z7083,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36164 ok36164)
