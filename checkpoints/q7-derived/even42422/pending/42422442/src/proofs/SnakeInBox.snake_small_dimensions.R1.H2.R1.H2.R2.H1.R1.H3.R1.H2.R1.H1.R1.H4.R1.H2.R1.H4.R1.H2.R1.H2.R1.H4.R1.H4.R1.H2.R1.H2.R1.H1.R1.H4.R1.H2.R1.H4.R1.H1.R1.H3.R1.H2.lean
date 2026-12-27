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
private def s16865 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 112162266251316) (lf 90119) (lf 90119)) (node (lf 3825606693) (lf 8707755005684329529380) (lf 3825606693) (lf 3825606693)) (lf 57729796874249) (lf 3424553)) (node (node (lf 7453250302387237781643) (lf 882790748645785614) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8781505959233624260750) (lf 1007711) (lf 3482023)) (node (node (lf 82209907429036952849072140) (lf 1098975076504469552) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 93694038668630720082395158) (lf 16443547813) (lf 864785697394393132)) (node (node (lf 846763051944411276) (lf 828740400520101902) (lf 846763051944411276) (lf 846763051944411276)) (lf 864795044384964764) (lf 17114783987) (lf 864776896805077020))) (node (node (node (lf 1089541) (lf 12885606464) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 8707691956389057855526) (lf 15772000427) (lf 15772000427)) (lf 130306960629957) (lf 3408183)) (node (node (lf 95117487743109) (lf 1044920335768289302) (lf 95117487743109) (lf 95117487743109)) (lf 4362477613) (lf 6510321741) (lf 3441023)) (node (node (lf 12013707411) (lf 1044949473161969744) (lf 12013707411) (lf 12013707411)) (lf 9076653869361651925142) (lf 1925227) (lf 107215269298240)) (node (node (lf 8191210140077751713934) (lf 7305649324896429572116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12819292319) (lf 2089211) (lf 98966650126366))) (node (node (node (lf 13221798021) (lf 698140414741495816) (lf 13221798021) (lf 13221798021)) (lf 130303739125925) (lf 1712209) (lf 3260741)) (node (node (lf 25840603766799) (lf 747687708499165220) (lf 25840603766799) (lf 25840603766799)) (lf 1466419) (lf 17114587295) (lf 878288799225069596)) (node (node (lf 47832447049751) (lf 6125057697579801018376) (lf 47832447049751) (lf 47832447049751)) (lf 1515701) (lf 140203773485231) (lf 17047249022)) (node (node (lf 1400995) (lf 891802890870751264) (lf 1400995) (lf 1400995)) (lf 106115624272048) (lf 3449251) (lf 864785692898099244))) (node (node (node (lf 13355835527) (lf 792718755963994124) (lf 13355835527) (lf 13355835527)) (lf 61026049777679) (lf 1712272) (lf 3539279)) (node (node (lf 783713206245908618) (lf 936839992360697894) (lf 783713206245908618) (lf 783713206245908618)) (lf 101716973740197) (lf 1925315) (lf 810737553727979550)) (node (node (lf 12416360585) (lf 8707908112678497615880) (lf 12416360585) (lf 12416360585)) (lf 1466523) (lf 893009) (lf 9664364560)) (node (node (lf 127005875364007) (lf 8560036937906308562980) (lf 127005875364007) (lf 127005875364007)) (lf 125357547602052) (lf 3277077) (lf 11677630510)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (node (lf 7046897701) (lf 8707800041680603316260) (lf 7046897701) (lf 7046897701)) (lf 15772246155) (lf 3457325)) (node (node (lf 42334217707533) (lf 1130534357884059662) (lf 42334217707533) (lf 42334217707533)) (lf 26941189365777) (lf 1810643) (lf 3162487)) (node (node (lf 97316511015053) (lf 936849887965347896) (lf 97316511015053) (lf 97316511015053)) (lf 93696104730988573316399126) (lf 6912794663) (lf 810743601377476654)) (node (node (lf 8117414155484147122316) (lf 6493992582353198022670) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4362592287) (lf 16577781943) (lf 10469670940))) (node (node (node (lf 4630585349) (lf 17046683720) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7305739412282139934768) (lf 1417261) (lf 1417261)) (lf 8707800064226900869260) (lf 3359035)) (node (node (lf 112711552868493) (lf 96760244731931) (lf 112711552868493) (lf 112711552868493)) (lf 401425) (lf 6241755165) (lf 734173610343907344)) (node (node (lf 1220629) (lf 1062977065811017832) (lf 1220629) (lf 1220629)) (lf 35737953558581) (lf 1941613) (lf 12886237248)) (node (node (lf 35736342749201) (lf 6493992586751244533782) (lf 35736342749201) (lf 35736342749201)) (lf 17114325151) (lf 8523800687) (lf 105563719991326))) (node (node (node (lf 2617319431) (lf 792718755695558664) (lf 2617319431) (lf 2617319431)) (lf 130304007577741) (lf 663625) (lf 3211591)) (node (node (lf 3154370575) (lf 891802896575283236) (lf 3154370575) (lf 3154370575)) (lf 16308936883) (lf 843811) (lf 878300893853155356)) (node (node (lf 12282159251) (lf 8560027915313891016712) (lf 12282159251) (lf 12282159251)) (lf 516139) (lf 131407344877742) (lf 6641530507245635469328)) (node (node (lf 99517413499013) (lf 828759092217905184) (lf 99517413499013) (lf 99517413499013)) (lf 1614019) (lf 3178761) (lf 112161729380396))) (node (node (node (lf 7305658333200028598407) (lf 936833944040112140) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91277957943850287122169870) (lf 51132995510293) (lf 3490135)) (node (node (lf 9346855575561) (lf 1098969578946330662) (lf 9346855575561) (lf 9346855575561)) (lf 9002857885867424759972) (lf 8929278100447367282850) (lf 107212987498526)) (node (node (lf 101165137297544) (lf 747674506507845644) (lf 101165137297544) (lf 101165137297544)) (lf 4362575925) (lf 7047094321) (lf 7084261378811794538524)) (node (node (lf 1035927981061849222) (lf 7674638258362913259556) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15436669122) (lf 3375389) (lf 139649654702126)))) (node (node (node (node (lf 1204359) (lf 12214501430) (lf 1204359) (lf 1204359)) (node (lf 7046832137) (lf 8707908128071660404772) (lf 7046832137) (lf 7046832137)) (lf 59928820162573) (lf 3440943)) (node (node (lf 81000834017446539126980612) (lf 891797948303196180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 401455) (lf 1827027) (lf 3342711)) (node (node (lf 97316510998665) (lf 1107986673805738040) (lf 97316510998665) (lf 97316510998665)) (lf 135802505339063) (lf 15638257831) (lf 11678277678)) (node (node (lf 86440483642843358226989070) (lf 7674584203072756809742) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 4228243487) (lf 2023657) (lf 6420241643651337650206))) (node (node (node (lf 10000343173) (lf 786516) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 8560181064089500958776) (lf 59926403915789) (lf 59926403915789)) (lf 5436432455) (lf 3522875)) (node (node (lf 112711552966797) (lf 107762541953056) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783057) (lf 794719) (lf 878297594512916496)) (node (node (lf 10537312403) (lf 1071986464089030764) (lf 10537312403) (lf 10537312403)) (lf 106115288719541) (lf 1067481769849749676) (lf 1597512)) (node (node (lf 53328528777233) (lf 7674638250666331865110) (lf 53328528777233) (lf 53328528777233)) (lf 4362543153) (lf 1148555359906676926) (lf 1144001175227203614))) (node (node (node (lf 4764917767) (lf 936833943771676680) (lf 4764917767) (lf 4764917767)) (lf 8707655931444491223180) (lf 663569) (lf 3457353)) (node (node (lf 87420906365063) (lf 1062939680268189732) (lf 87420906365063) (lf 87420906365063)) (lf 1482805) (lf 1990885) (lf 107212853379100)) (node (node (lf 100615985488019) (lf 7674593206973476683784) (lf 100615985488019) (lf 100615985488019)) (lf 1564861) (lf 7449976881) (lf 6715326490739862650896)) (node (node (lf 1026919682631049378) (lf 1062950674377408544) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1613893) (lf 3195149) (lf 11543511084))) (node (node (node (lf 9731907719) (lf 85221680873486) (lf 9731907719) (lf 9731907719)) (lf 131403519221927) (lf 65426780905495) (lf 3539291)) (node (node (lf 26940249612303) (lf 882802294390292528) (lf 26940249612303) (lf 26940249612303)) (lf 1499191) (lf 7852564549) (lf 89620801650718)) (node (node (lf 1302683) (lf 7305649320498383061004) (lf 1302683) (lf 1302683)) (lf 4094074909) (lf 13724904574675183108148) (lf 783712102706954268)) (node (node (lf 2617548809) (lf 7305739405685070168100) (lf 2617548809) (lf 2617548809)) (lf 44535120453701) (lf 3408159) (lf 864790090944610356)))) (node (node (node (node (lf 1335435) (lf 12885491776) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8560081975002093977638) (lf 1400875) (lf 1400875)) (lf 130305886871749) (lf 3375413)) (node (node (lf 112709673787531) (lf 738675561106538518) (lf 112709673787531) (lf 112709673787531)) (lf 4362477613) (lf 1663131) (lf 3416479)) (node (node (lf 792713258540826760) (lf 1062957274601717828) (lf 792713258540826760) (lf 792713258540826760)) (lf 135801968418967) (lf 16577781927) (lf 12215148598)) (node (node (lf 855771350710796430) (lf 6494001589552452780046) (lf 855771350710796430) (lf 855771350710796430)) (lf 12953575599) (lf 16443580601) (lf 783713203023888414))) (node (node (node (lf 11074117765) (lf 17046683744) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 8781713156148537688168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 7449665551) (lf 3473729)) (node (node (lf 7527046286980976582794) (lf 129752774836256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 97318457409680) (lf 6376054815) (lf 107212048089104)) (node (node (lf 12147925125) (lf 747672307484590088) (lf 12147925125) (lf 12147925125)) (lf 12953526455) (lf 1040495) (lf 1597526)) (node (node (lf 10625756950164884652048) (lf 8781695096670051434518) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115557171377) (lf 794689) (lf 810742497369554988))) (node (node (node (lf 11208302727) (lf 698136016963354636) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 6510223377) (lf 3359055)) (node (node (lf 96217938911367) (lf 828753601303609382) (lf 96217938911367) (lf 96217938911367)) (lf 64325255864357) (lf 1990887) (lf 10940022812)) (node (node (lf 1237141) (lf 8560081958509419560968) (lf 1237141) (lf 1237141)) (lf 1564851) (lf 909393) (lf 6420241635954756255760)) (node (node (lf 1368103) (lf 6494001601647080685604) (lf 1368103) (lf 1368103)) (lf 125907840311429) (lf 3375377) (lf 819750796135940142))) (node (node (node (lf 2885787659) (lf 738668412469018638) (lf 2885787659) (lf 2885787659)) (lf 131403384938639) (lf 761939) (lf 3473761)) (node (node (lf 44531361882121) (lf 1044931878828441648) (lf 44531361882121) (lf 44531361882121)) (lf 65424767508503) (lf 16443613413) (lf 1144021518340046878)) (node (node (lf 85835946946058649289785356) (lf 6051198666989325418510) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12953559197) (lf 2023543) (lf 98966515908636)) (node (node (lf 7046832167) (lf 7305793448880598712356) (lf 7046832167) (lf 7046832167)) (lf 57729259986953) (lf 3522847) (lf 98961684234292))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98962489655348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 8781541981979301953572) (lf 3288637449) (lf 3288637449)) (lf 12101532530700077023240) (lf 3375405)) (node (node (lf 1155085) (lf 1044920335231418382) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 680011) (lf 3178869)) (node (node (lf 82209907429036952849072136) (lf 1107982275759226928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 93696104730989123407855638) (lf 15369543845) (lf 918828892922937388)) (node (node (lf 990878240020267148) (lf 936826793187606542) (lf 990878240020267148) (lf 990878240020267148)) (lf 1564735) (lf 16577880247) (lf 105563585773596))) (node (node (node (lf 872488965) (lf 12885688384) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 8781478932684030279718) (lf 11745452171) (lf 11745452171)) (lf 130305886822541) (lf 3424567)) (node (node (lf 112709673787525) (lf 1062934734277804054) (lf 112709673787525) (lf 112709673787525)) (lf 3288702993) (lf 6510321693) (lf 3473791)) (node (node (lf 12013723795) (lf 1062963871671484496) (lf 12013723795) (lf 12013723795)) (lf 9076626847213796245654) (lf 16040960235) (lf 107215269314624)) (node (node (lf 18144022470673) (lf 7674584206371291693076) (lf 18144022470673) (lf 18144022470673)) (lf 17114325175) (lf 2056435) (lf 819742000042917918))) (node (node (node (lf 7231862348606289805445) (lf 85221278220296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318390243469) (lf 663629) (lf 3293509)) (node (node (lf 2080514063) (lf 792723704772952100) (lf 2080514063) (lf 2080514063)) (lf 3691421747) (lf 6510223393) (lf 878296495806578716)) (node (node (lf 10256777031044682629126) (lf 6493992579054663139336) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1581241) (lf 140203773452463) (lf 5829873768000938803216)) (node (node (lf 1466531) (lf 792724797103849504) (lf 1466531) (lf 1466531)) (lf 106115490054320) (lf 3482023) (lf 105564659515436))) (node (node (node (lf 11208417415) (lf 828747552983023628) (lf 11208417415) (lf 11208417415)) (lf 91276186993368266130636814) (lf 14027423888) (lf 3359063)) (node (node (lf 783713206245908614) (lf 1044926383417786406) (lf 783713206245908614) (lf 783713206245908614)) (lf 101716973625493) (lf 1925283) (lf 878300893987373086)) (node (node (lf 1220745) (lf 8781713103371979554824) (lf 1220745) (lf 1220745)) (lf 1400987) (lf 892977) (lf 9664380944)) (node (node (lf 819750800901554310) (lf 8707610890496253411364) (lf 819750800901554310) (lf 819750800901554310)) (lf 1630279) (lf 3162391) (lf 11677646894)))) (node (node (node (node (lf 1335429) (lf 864791190456238134) (lf 1335429) (lf 1335429)) (node (lf 7046733833) (lf 8781587017975575740452) (lf 7046733833) (lf 7046733833)) (lf 1053954476615417994) (lf 3506477)) (node (node (lf 42334217805837) (lf 85222083526676) (lf 42334217805837) (lf 42334217805837)) (lf 3288719405) (lf 1810635) (lf 3252619)) (node (node (lf 97316511015049) (lf 1044936279022436408) (lf 97316511015049) (lf 97316511015049)) (lf 101717107957927) (lf 16040927463) (lf 878301994572759086)) (node (node (lf 1302559) (lf 6789140487533087719438) (lf 1302559) (lf 1302559)) (lf 4228309039) (lf 140204310421687) (lf 10469687324))) (node (node (node (lf 2483134469) (lf 13690912844) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 8560118009296671146032) (lf 26941055082509) (lf 26941055082509)) (lf 8707854109071898132620) (lf 3440955)) (node (node (lf 95118293049477) (lf 96767425511456) (lf 95118293049477) (lf 95118293049477)) (lf 4362477585) (lf 14832738461) (lf 878288798419763216)) (node (node (lf 46732801187861) (lf 1071984265065775208) (lf 46732801187861) (lf 46732801187861)) (lf 3825655861) (lf 7315497005) (lf 13087801408)) (node (node (lf 53328528793617) (lf 7231862349700968775702) (lf 53328528793617) (lf 53328528793617)) (lf 1581121) (lf 115457101795695841518534718) (lf 10603790366))) (node (node (node (lf 4764803079) (lf 828747552714588168) (lf 4764803079) (lf 4764803079)) (lf 130303739076749) (lf 5436416017) (lf 3260743)) (node (node (lf 81604190059559036492267526) (lf 1130512369127571492) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 12282388627) (lf 106994141370981130044981282) (lf 878307490923020316)) (node (node (lf 10671546503) (lf 8707601867903835865096) (lf 10671546503) (lf 10671546503)) (lf 417835) (lf 139654017663150) (lf 7084252365015470014480)) (node (node (lf 125906229502117) (lf 936845484885409824) (lf 125906229502117) (lf 125906229502117)) (lf 1630403) (lf 3211529) (lf 11543412780))) (node (node (node (lf 1122313) (lf 1044920335097200652) (lf 1122313) (lf 1122313)) (lf 91277957943850287122137102) (lf 64327135043605) (lf 3539287)) (node (node (lf 18143082831885) (lf 1107976778201088038) (lf 18143082831885) (lf 18143082831885)) (lf 9002857885867424759956) (lf 7315726437) (lf 918841536971112478)) (node (node (lf 237595) (lf 792710503452639244) (lf 237595) (lf 237595)) (lf 4362575917) (lf 7986913395) (lf 711654509474201628)) (node (node (lf 8486322024707295297670) (lf 8560081973902582349860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356253318) (lf 3391773) (lf 819754094670823476)))) (node (node (node (node (lf 1335431) (lf 12214517814) (lf 1335431) (lf 1335431)) (node (lf 7046897673) (lf 8781695104366632828964) (lf 7046897673) (lf 7046897673)) (lf 59928551661581) (lf 3457327)) (node (node (lf 81000834017453136398098436) (lf 936833944576983060) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 35737416622097) (lf 1827019) (lf 3449251)) (node (node (lf 114908697043081) (lf 891820488761327684) (lf 114908697043081) (lf 114908697043081)) (lf 101717107859607) (lf 16577847527) (lf 107214463893556)) (node (node (lf 86441664369572614550798358) (lf 8560027918612425900046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341871) (lf 16577798329) (lf 774706003769131038))) (node (node (node (lf 11074084997) (lf 17046683732) (lf 11074084997) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 8707800052675719594040) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 7449747527) (lf 3350935)) (node (node (lf 6346382602072256233604) (lf 108862053597216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 106114751766673) (lf 6510338079) (lf 878307490117713936)) (node (node (lf 12147925139) (lf 1099008061853302892) (lf 12147925139) (lf 12147925139)) (lf 12416639157) (lf 130307833036972) (lf 13691543628)) (node (node (lf 53330676293661) (lf 8560081966206000955414) (lf 53330676293661) (lf 53330676293661)) (lf 4362543137) (lf 9408965512754617893054) (lf 139648580960286))) (node (node (node (lf 4765048839) (lf 1044920334828765192) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488486540) (lf 53331750395921) (lf 3391821)) (node (node (lf 96216999387271) (lf 1071946881670430756) (lf 96216999387271) (lf 96216999387271)) (lf 31339638579237) (lf 1876163) (lf 107212853395484)) (node (node (lf 100615985488007) (lf 8560036922513145774088) (lf 100615985488007) (lf 100615985488007)) (lf 1548467) (lf 909417) (lf 7084261372214724771856)) (node (node (lf 1026915284114751620) (lf 891820483057057824) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 46734412161093) (lf 3244301) (lf 139649520484396))) (node (node (node (lf 9731907717) (lf 137998239006734) (lf 9731907717) (lf 9731907717)) (lf 131403519221903) (lf 12618104422856248672326) (lf 3318163)) (node (node (lf 44532435656719) (lf 891809493645049904) (lf 44532435656719) (lf 44532435656719)) (lf 31339772796967) (lf 15906709733) (lf 107212987695134)) (node (node (lf 1269907) (lf 7674584201973245181964) (lf 1269907) (lf 1269907)) (lf 4094009373) (lf 16443662517) (lf 95667980976156)) (node (node (lf 7046750245) (lf 7674674287159932289060) (lf 7046750245) (lf 7046750245)) (lf 57729259987013) (lf 3440927) (lf 105565196386356)))) (node (node (node (node (lf 1597579) (lf 112163071557696) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 7305739406784581795878) (lf 3154485291) (lf 3154485291)) (lf 130306155323589) (lf 3391797)) (node (node (lf 95118293049483) (lf 747682760361295894) (lf 95118293049483) (lf 95118293049483)) (lf 3288702993) (lf 9224371956932425629850) (lf 3359103)) (node (node (lf 936828446616682632) (lf 1071964473856475204) (lf 936828446616682632) (lf 936828446616682632)) (lf 135801968320663) (lf 15503777959) (lf 13087719478)) (node (node (lf 999886538786652302) (lf 6789149494732342476814) (lf 999886538786652302) (lf 999886538786652302)) (lf 12953575583) (lf 1908921) (lf 95668115193886))) (node (node (node (lf 13221601413) (lf 698134917183275016) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 12322920488879407054918) (lf 3547567)) (node (node (lf 7527046286980775231620) (lf 130852286480416) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 864788446912544912) (lf 1040479) (lf 10939924496)) (node (node (lf 99516339626117) (lf 792708304429383688) (lf 99516339626117) (lf 99516339626117)) (lf 1515703) (lf 8523735087) (lf 1335392)) (node (node (lf 319523) (lf 747687700647411744) (lf 319523) (lf 319523)) (lf 869299194305118384) (lf 3162371) (lf 98967589650476))) (node (node (node (lf 13355786375) (lf 85221546655756) (lf 13355786375) (lf 13355786375)) (lf 26941189316623) (lf 1712332) (lf 3440975)) (node (node (lf 6420178585566483398790) (lf 828753599156125734) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 64325255864341) (lf 1892547) (lf 13087506460)) (node (node (lf 12416376969) (lf 7674674271766769500168) (lf 12416376969) (lf 12416376969)) (lf 1564843) (lf 909361) (lf 98965710602256)) (node (node (lf 3691372583) (lf 6789149506826970382372) (lf 3691372583) (lf 3691372583)) (lf 125358017388738) (lf 3408145) (lf 100067235512366))) (node (node (node (lf 9597722763) (lf 747682759824424974) (lf 9597722763) (lf 9597722763)) (lf 7010555477762724118670) (lf 761931) (lf 3514795)) (node (node (lf 26940249612301) (lf 1062946279485440048) (lf 26940249612301) (lf 26940249612301)) (lf 30239992635415) (lf 15906676933) (lf 783720904101576748)) (node (node (lf 85837127663781805736280084) (lf 6051207674188580175886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685058221) (lf 69826975031351) (lf 9371756723147742019612)) (node (node (lf 3825524745) (lf 7674728330355460833316) (lf 3825524745) (lf 3825524745)) (lf 57729796874309) (lf 3244321) (lf 98961818452020))))) (node (node (node (node (node (lf 1106053) (lf 12080300084) (lf 1106053) (lf 1106053)) (node (lf 7046832165) (lf 9002902910864219226148) (lf 7046832165) (lf 7046832165)) (lf 630859) (lf 3391789)) (node (node (lf 24740957921293) (lf 1062934733740933134) (lf 24740957921293) (lf 24740957921293)) (lf 3288719405) (lf 104576584825608356753915930) (lf 3277173)) (node (node (lf 82209907429036952849055752) (lf 882806692436803640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 93696104703966975552176150) (lf 7047274567) (lf 918841537910636588)) (node (node (lf 990895282651873428) (lf 1062927584633028622) (lf 990895282651873428) (lf 990895282651873428)) (lf 4362592311) (lf 17114783975) (lf 10469572636))) (node (node (node (lf 1409359877) (lf 139650862661696) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 8707908129171172032550) (lf 15772016811) (lf 15772016811)) (lf 8707854109071898132676) (lf 3473719)) (node (node (lf 95118293082253) (lf 90170355646496) (lf 95118293082253) (lf 95118293082253)) (lf 4362477585) (lf 6241820749) (lf 3506559)) (node (node (lf 14161207443) (lf 1071971070926241872) (lf 14161207443) (lf 14161207443)) (lf 9076653869361651826838) (lf 16040943819) (lf 105564055797824)) (node (node (lf 35736342749213) (lf 6494001592850987663380) (lf 35736342749213) (lf 35736342749213)) (lf 12819226783) (lf 2056427) (lf 100066161770526))) (node (node (node (lf 1105927) (lf 738675560167014408) (lf 1105927) (lf 1105927)) (lf 130304007577765) (lf 5436448785) (lf 3342661)) (node (node (lf 3154255887) (lf 828752501791981604) (lf 3154255887) (lf 3154255887)) (lf 12282405043) (lf 12986944728738600452128) (lf 783715955829489692)) (node (node (lf 10256777044238822162438) (lf 6789140484234552836104) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 499755) (lf 139654017663206) (lf 6346382602065745772560)) (node (node (lf 1351717) (lf 828753594659684384) (lf 1351717) (lf 1351717)) (lf 565315) (lf 3514795) (lf 918828887084433452))) (node (node (node (lf 13355901063) (lf 882790748511567884) (lf 13355901063) (lf 13355901063)) (lf 91277957943850287122169894) (lf 5839167571) (lf 3424599)) (node (node (lf 783713206178758790) (lf 1062940781927301158) (lf 783713206178758790) (lf 783713206178758790)) (lf 134702591025317) (lf 1990851) (lf 878301993499017246)) (node (node (lf 1515669) (lf 6051171644292049518604) (lf 1515669) (lf 1515669)) (lf 9224227824150015983770) (lf 860241) (lf 9664462864)) (node (node (lf 1035927981531652258) (lf 6789194542823244169252) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 5839069255) (lf 3277079) (lf 11677728814)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (node (lf 3825606665) (lf 9002947946860493013028) (lf 3825606665) (lf 3825606665)) (lf 1679437) (lf 3359023)) (node (node (lf 80999653353768227677749252) (lf 792718756500865044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 4362477615) (lf 2056413) (lf 3277175)) (node (node (lf 114908697059465) (lf 1062950677531951160) (lf 114908697059465) (lf 114908697059465)) (lf 135802102669491) (lf 16577798375) (lf 95668450951214)) (node (node (lf 18144022421519) (lf 7231862345302922264590) (lf 18144022421519) (lf 18144022421519)) (lf 4228309023) (lf 140204310323383) (lf 10469769244))) (node (node (node (lf 4630618117) (lf 13690994764) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 8707691961886615994416) (lf 59926672416805) (lf 59926672416805)) (lf 8707854107422429315212) (lf 3473723)) (node (node (lf 112710479093893) (lf 96765278027808) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783085) (lf 14832730268) (lf 878296495001272336)) (node (node (lf 10182836931262867980292) (lf 1099005862830047336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4362543159) (lf 130307833233612) (lf 112163272884296)) (node (node (lf 53330676293663) (lf 7305649325995941199894) (lf 53330676293663) (lf 53330676293663)) (lf 35738356228129) (lf 1148555360443678910) (lf 10603905054))) (node (node (node (lf 1543626759) (lf 882790748243132424) (lf 1543626759) (lf 1543626759)) (lf 6936768500368374268044) (lf 794705) (lf 3293511)) (node (node (lf 87420906365067) (lf 1044925283906158628) (lf 87420906365067) (lf 87420906365067)) (lf 16308953267) (lf 1892581) (lf 107212853280796)) (node (node (lf 12282224791) (lf 6494001586253917896712) (lf 12282224791) (lf 12282224791)) (lf 1007659) (lf 139654017630382) (lf 85771570872336)) (node (node (lf 125905692565637) (lf 1044931877552914464) (lf 125905692565637) (lf 125905692565637)) (lf 1663171) (lf 3326217) (lf 94564443144236))) (node (node (node (lf 4899086345) (lf 1062934733606715404) (lf 4899086345) (lf 4899086345)) (lf 131403519221931) (lf 47834326425623) (lf 3440987)) (node (node (lf 26939175854093) (lf 828759098861748272) (lf 26939175854093) (lf 26939175854093)) (lf 9002839869819446395028) (lf 7047258181) (lf 107212987596830)) (node (node (lf 253979) (lf 828739301008474124) (lf 253979) (lf 253979)) (lf 4362575901) (lf 16577880243) (lf 86871887822876)) (node (node (lf 3288653861) (lf 8707655926492527198244) (lf 3288653861) (lf 3288653861)) (lf 126457193447558) (lf 3473693) (lf 100067638165556)))) (node (node (node (node (lf 1597575) (lf 12214599734) (lf 1597575) (lf 1597575)) (node (lf 10920940892388130586632) (lf 8781713118765142343716) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 100344827939109294114947140) (lf 3506479)) (node (node (lf 86321394720907) (lf 1044920335634071572) (lf 86321394720907) (lf 86321394720907)) (lf 4362477615) (lf 1826971) (lf 3187075)) (node (node (lf 114910844559501) (lf 936856485035114564) (lf 114910844559501) (lf 114910844559501)) (lf 135802102669479) (lf 16040911047) (lf 918833290969448500)) (node (node (lf 86441664369572614550798350) (lf 8781388847497343172622) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8523341855) (lf 2023609) (lf 94568603549726))) (node (node (node (lf 13221568645) (lf 786518) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 8707908139066776682552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5436399631) (lf 3375425)) (node (node (lf 7526974222789667537028) (lf 114359611818016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 864788446912544912) (lf 778327) (lf 89619861930000)) (node (node (lf 10537312389) (lf 1108015261108060268) (lf 10537312389) (lf 10537312389)) (lf 12416639157) (lf 130307430383788) (lf 13691805772)) (node (node (lf 53330676293649) (lf 8707655918795945803798) (lf 53330676293649) (lf 53330676293649)) (lf 4362477601) (lf 1040481) (lf 783720899605282860))) (node (node (node (lf 9597689991) (lf 1062934733338279944) (lf 9597689991) (lf 9597689991)) (lf 8707709974640019669132) (lf 5436448785) (lf 3457357)) (node (node (lf 96217938927759) (lf 1107975678689460260) (lf 96217938927759) (lf 96217938927759)) (lf 31339638579221) (lf 1876131) (lf 89620667432988)) (node (node (lf 819742003734659206) (lf 8707610875103090622472) (lf 819742003734659206) (lf 819742003734659206)) (lf 1548459) (lf 7449944145) (lf 711647910793822224)) (node (node (lf 1026919682161262724) (lf 936857579513495584) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 97926681079912863791333380) (lf 3260685) (lf 810743596881182766))) (node (node (node (lf 79174032212100) (lf 738668406630473742) (lf 79174032212100) (lf 79174032212100)) (lf 131403384971431) (lf 12617996332616565440534) (lf 3375457)) (node (node (lf 18143082815497) (lf 936845489918836784) (lf 18143082815497) (lf 18143082815497)) (lf 31339772698647) (lf 15638241477) (lf 10940039198)) (node (node (lf 1269899) (lf 6494001588452941152268) (lf 1269899) (lf 1269899)) (lf 12953559221) (lf 16443547829) (lf 810733699665920028)) (node (node (lf 3825606695) (lf 8560118002699601379364) (lf 3825606695) (lf 3825606695)) (lf 40136939708425) (lf 3473695) (lf 9371810779537410097204)))) (node (node (node (node (lf 1597587) (lf 12885590080) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 7674674288259443916838) (lf 11745468587) (lf 11745468587)) (lf 114912724033677) (lf 3424565)) (node (node (lf 112710479093899) (lf 792718756635082774) (lf 112710479093899) (lf 112710479093899)) (lf 401453) (lf 1810525) (lf 3383707)) (node (node (lf 936845489248239752) (lf 1044943975603830854) (lf 936845489248239752) (lf 936845489248239752)) (lf 7010591510958326464662) (lf 860233) (lf 107215269199936)) (node (node (lf 999903581552459926) (lf 7674638246268285353998) (lf 999903581552459926) (lf 999903581552459926)) (lf 17114341567) (lf 135256306679992) (lf 810734799177547806))) (node (node (node (lf 11074183301) (lf 698136016694919176) (lf 11074183301) (lf 11074183301)) (lf 97318390292645) (lf 12322920488879407054862) (lf 3195205)) (node (node (lf 7527046286980976582788) (lf 134150821412896) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 105564995960976) (lf 778271) (lf 1144021517400522768)) (node (node (lf 810733704834072708) (lf 828737101985218568) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953526453) (lf 909359) (lf 1597536)) (node (node (lf 1351843) (lf 792723697592205344) (lf 1351843) (lf 1351843)) (lf 106115624304824) (lf 3195139) (lf 819749696624312364))) (node (node (node (lf 10134610055) (lf 738675560435449868) (lf 10134610055) (lf 10134610055)) (lf 61026184060967) (lf 14027423888) (lf 3457359)) (node (node (lf 711647915559436422) (lf 882796796832153638) (lf 711647915559436422) (lf 711647915559436422)) (lf 93089501971846011145191444) (lf 1892515) (lf 774708756708950046)) (node (node (lf 1237129) (lf 8560117987306438590472) (lf 1237129) (lf 1237129)) (lf 1564827) (lf 7449747505) (lf 819734301850910736)) (node (node (lf 88859811120685952352403462) (lf 7305658340891777351716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 112163408068740) (lf 3457297) (lf 864786792409727022))) (node (node (node (lf 11476787339) (lf 792718756098211854) (lf 11476787339) (lf 11476787339)) (lf 8781505959783715651750) (lf 1007709) (lf 3260771)) (node (node (lf 44532435656717) (lf 1062946277337956400) (lf 44532435656717) (lf 44532435656717)) (lf 65424633258007) (lf 15906676901) (lf 878297596391964716)) (node (node (lf 85837127663781805736280076) (lf 738668406630514702) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12685058205) (lf 13798732086116386390070) (lf 100066027552796)) (node (node (lf 7046897703) (lf 7674737337554715590692) (lf 7046897703) (lf 7046897703)) (lf 44535120437257) (lf 3277089) (lf 98962489540660))))) (node (node (node (node (node (lf 1138821) (lf 12080382004) (lf 1138821) (lf 1138821)) (node (lf 3825508361) (lf 8560226089090658467876) (lf 3825508361) (lf 3825508361)) (lf 13758980235) (lf 3440941)) (node (node (lf 42333143965709) (lf 1071941932995690510) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622125) (lf 1827037) (lf 3309941)) (node (node (lf 79724190736521) (lf 891813891691561016) (lf 79724190736521) (lf 79724190736521)) (lf 93696104730989123407757334) (lf 7986798663) (lf 11544059948)) (node (node (lf 990895282651873420) (lf 6125057700878335901710) (lf 990895282651873420) (lf 990895282651873420)) (lf 4362592303) (lf 17114783927) (lf 918820091528314908))) (node (node (node (lf 2483101701) (lf 786504) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 8781713119864653971494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8117504253868195217548) (lf 3506487)) (node (node (lf 112710479126669) (lf 91269867290656) (lf 112710479126669) (lf 112710479126669)) (lf 532529) (lf 6241820701) (lf 878287698908119056)) (node (node (lf 7748434236364146507923) (lf 1098992668690514000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1515577) (lf 16040943787) (lf 107215269396544)) (node (node (lf 53328528793629) (lf 8560181044298291658772) (lf 53328528793629) (lf 53328528793629)) (lf 17114325167) (lf 2089087) (lf 864777996316704798))) (node (node (node (lf 1543577607) (lf 747682759421771784) (lf 1543577607) (lf 1543577607)) (lf 103915728511117) (lf 6510223433) (lf 3162439)) (node (node (lf 2080497675) (lf 882795697320525860) (lf 2080497675) (lf 2080497675)) (lf 12148170899) (lf 827427) (lf 878297595318222876)) (node (node (lf 10671546515) (lf 7674584199774221926408) (lf 10671546515) (lf 10671546515)) (lf 516147) (lf 1144045712696983726) (lf 6420169578360718196752)) (node (node (lf 3557138469) (lf 1044926379994693664) (lf 3557138469) (lf 3557138469)) (lf 581699) (lf 3547567) (lf 94564443029548))) (node (node (node (lf 13356032135) (lf 891797947766325260) (lf 13356032135) (lf 13356032135)) (lf 91277957880799342247591950) (lf 133055068520594) (lf 3473751)) (node (node (lf 1187857) (lf 1071947981182058534) (lf 1187857) (lf 1187857)) (lf 6936804533563976614036) (lf 1990819) (lf 878307491057238046)) (node (node (lf 1515657) (lf 738667307118886924) (lf 1515657) (lf 1515657)) (lf 1548349) (lf 860209) (lf 139647641436176)) (node (node (lf 1035923583015338118) (lf 7305703376888051138596) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 98531217821732469624815622) (lf 3326231) (lf 1144009971320225838)))) (node (node (node (node (lf 1138823) (lf 9371810780636921724982) (lf 1138823) (lf 1138823)) (node (lf 7046897713) (lf 9076734923155465437220) (lf 7046897713) (lf 7046897713)) (lf 44535388872717) (lf 3408175)) (node (node (lf 81000833945388945089052676) (lf 828747553519894548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 3288719377) (lf 1810587) (lf 3309943)) (node (node (lf 114910844559503) (lf 1071957876786708536) (lf 114910844559503) (lf 114910844559503)) (lf 105015777091751) (lf 15638257863) (lf 107214061338670)) (node (node (lf 34636831121431) (lf 7305649321597894688782) (lf 34636831121431) (lf 34636831121431)) (lf 8523341879) (lf 2023669) (lf 139648446742556))) (node (node (node (lf 9463472261) (lf 139651667968076) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 8707800048277673082928) (lf 59926672416781) (lf 59926672416781)) (lf 8707854109071898083468) (lf 3506491)) (node (node (lf 112711552835717) (lf 101165472088096) (lf 112711552835717) (lf 112711552835717)) (lf 97318524526737) (lf 6510338135) (lf 783715955024183312)) (node (node (lf 10182981046450943836164) (lf 1108013062084804712) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4362543157) (lf 130307833233580) (lf 13086916680)) (node (node (lf 35736342732817) (lf 7674584207470803320854) (lf 35736342732817) (lf 35736342732817)) (lf 35737953509409) (lf 1148555360443547838) (lf 10603986974))) (node (node (node (lf 2617434119) (lf 891797947497889800) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488486564) (lf 6510223377) (lf 3342663)) (node (node (lf 96216999387275) (lf 1062939682415673380) (lf 96216999387275) (lf 96216999387275)) (lf 8929043885775664726162) (lf 1925349) (lf 918841536836894748)) (node (node (lf 12282159239) (lf 6789149491433807593480) (lf 12282159239) (lf 12282159239)) (lf 94905178124558540946620442) (lf 909421) (lf 6420178585559972954128)) (node (node (lf 810742502000967812) (lf 1062946276330831904) (lf 810742502000967812) (lf 810742502000967812)) (lf 1728707) (lf 3178765) (lf 11543429164))) (node (node (node (lf 9740205138888510980100) (lf 1071941932861472780) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 97318524477583) (lf 52232641372183) (lf 3473755)) (node (node (lf 44531361898509) (lf 828759096714264624) (lf 44531361898509) (lf 44531361898509)) (lf 9002857885867424645268) (lf 7315693637) (lf 107212987613214)) (node (node (lf 1286299) (lf 936825693675978764) (lf 1286299) (lf 1286299)) (lf 4094074925) (lf 9224480056519836713138) (lf 94568469331996)) (node (node (lf 3825524773) (lf 9076590807967389319204) (lf 3825524773) (lf 3825524773)) (lf 126457193447558) (lf 3359007) (lf 864790089333997620)))) (node (node (node (node (lf 1204363) (lf 139650191573046) (lf 1204363) (lf 1204363)) (node (lf 10920940896786848186376) (lf 6789194543922755797030) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 100344827939109294114947084) (lf 3522863)) (node (node (lf 95117487743115) (lf 1062934734143586324) (lf 95117487743115) (lf 95117487743115)) (lf 3288719377) (lf 1728667) (lf 3219847)) (node (node (lf 114910844559497) (lf 1044942876092203076) (lf 114910844559497) (lf 114910844559497)) (lf 135802102669463) (lf 16040911015) (lf 107214463991860)) (node (node (lf 86441664369572064459407374) (lf 9002749776382260445198) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12953575607) (lf 2007273) (lf 783713202352799774))) (node (node (node (lf 10000375941) (lf 17046683734) (lf 10000375941) (lf 10000375941)) (node (lf 90673421184014633310388236) (lf 8707800060372300988486) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 7449747471) (lf 3408193)) (node (node (lf 7527046280383705464964) (lf 127553751547936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 105564995961004) (lf 8523604055) (lf 107212047974416)) (node (node (lf 12147990677) (lf 738665108095631368) (lf 12147990677) (lf 12147990677)) (lf 12953526455) (lf 1957999) (lf 1597524)) (node (node (lf 10625612834976808796176) (lf 8781442895090918227990) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 96716463925156082222497824) (lf 1040449) (lf 9371729710346070769708))) (node (node (node (lf 10134560903) (lf 1071941932593037320) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 53331750363153) (lf 3490125)) (node (node (lf 96217938911371) (lf 792724804284579878) (lf 96217938911371) (lf 96217938911371)) (lf 31339638464533) (lf 1925351) (lf 107212853477404)) (node (node (lf 12416376981) (lf 6789194527430081380360) (lf 12416376981) (lf 12416376981)) (lf 1548443) (lf 7449944113) (lf 86871082516496)) (node (node (lf 8412526040113556504708) (lf 1062963868517138464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681115941660810297348) (lf 3162383) (lf 98967723868206))) (node (node (node (lf 1006739467) (lf 738675560569667598) (lf 1006739467) (lf 1006739467)) (lf 131403384971407) (lf 12618104422856248672278) (lf 3408225)) (node (node (lf 26939175837705) (lf 1044931880975925296) (lf 26939175837705) (lf 26939175837705)) (lf 65424767508519) (lf 15638241445) (lf 13087522846)) (node (node (lf 18143888187405) (lf 6789194529629104635916) (lf 18143888187405) (lf 18143888187405)) (lf 12953559213) (lf 134706416615604) (lf 810733701276532764)) (node (node (lf 3288653833) (lf 8707691955289546227748) (lf 3288653833) (lf 3288653833)) (lf 57729796874311) (lf 3490079) (lf 918833285130944564)))) (node (node (node (node (lf 7158066364012550996100) (lf 105559559422016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 8560118003799113007142) (lf 11611234443) (lf 11611234443)) (lf 130306155323533) (lf 3359031)) (node (node (lf 86321394720901) (lf 828747553654112278) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605713) (lf 6510321749) (lf 3408255)) (node (node (lf 1543675923) (lf 1062958374113345606) (lf 1543675923) (lf 1543675923)) (lf 9076653869361651925158) (lf 15638249700) (lf 918841539252813888)) (node (node (lf 999903581552459918) (lf 8781587005880947834894) (lf 999903581552459918) (lf 999903581552459918)) (lf 12819292335) (lf 1040507) (lf 810734800788160542))) (node (node (node (lf 13221666949) (lf 698139315229851656) (lf 13221666949) (lf 13221666949)) (lf 97318390292621) (lf 12322920488879407022094) (lf 3227973)) (node (node (lf 1171471) (lf 135250333057056) (lf 1171471) (lf 1171471)) (lf 105564995944592) (lf 8523603999) (lf 734173611149213724)) (node (node (lf 1237015) (lf 1044909887320227848) (lf 1237015) (lf 1237015)) (lf 12953526453) (lf 8523735087) (lf 17046986878)) (node (node (lf 1368227) (lf 828752495148040224) (lf 1368227) (lf 1368227)) (lf 106115624304816) (lf 3318163) (lf 100067101294636))) (node (node (node (lf 11208351879) (lf 747682759690207244) (lf 11208351879) (lf 11208351879)) (lf 61026184060943) (lf 14027423888) (lf 3490127)) (node (node (lf 783705509597364358) (lf 891803996086911014) (lf 783705509597364358) (lf 783705509597364358)) (lf 93091568025198314593337380) (lf 1990891) (lf 878296495940796446)) (node (node (lf 1515671) (lf 8707691939896383438856) (lf 1515671) (lf 1515671)) (lf 1466539) (lf 893033) (lf 105562780467216)) (node (node (lf 100617059360903) (lf 7674593222366639472676) (lf 100617059360903) (lf 100617059360903)) (lf 1026932878448541828) (lf 3490065) (lf 105564793733166))) (node (node (node (lf 13624270987) (lf 828747553117241358) (lf 13624270987) (lf 13624270987)) (lf 8781505959783715651726) (lf 778315) (lf 3285391)) (node (node (lf 26940249612297) (lf 1071953478740197424) (lf 26940249612297) (lf 26940249612297)) (lf 65424633159703) (lf 16443547845) (lf 810742501865848876)) (node (node (lf 85837127663780156267462668) (lf 792711602964267022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12684992669) (lf 13798700558169410289718) (lf 864776895999770652)) (node (node (lf 7046750217) (lf 8560181053094384680996) (lf 7046750217) (lf 7046750217)) (lf 57729259970569) (lf 3260711) (lf 918833286473154612))))))
set_option maxRecDepth 524288 in
private def p16865 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27cc0ee89e9062a14641ea81e483c7251c08f805313fa0fe41e381ff13be06fc10989f303ba27a40f48a0f064a11c4325867f0bca051417881e283d306fc0f444cb8bd60eda1ebc3c507ad0c4e189806303c70f540f144c98a262b1a1f6c3d503cd0f862a98a0a87ab09bc12cc271157902de07381dd13d2251c029800f09d602dc1ea40478092011c0df89de808f012402389df135e0c4c33441e98a322b220eec56700a7014c2cd8a0680a7014c503850f0796077402d83ec83bb077426489de83bb281c02981bb8a1e0f2c03383ec80a7281c0298ac48287142c28f405393fa014c0a1894700aa264450381e900a6050c4a3805913be015c4d782f513fa14240dd80551322011450385910b2e283c50684710ad615fc346867f0bfe077421c82591416193428f414380a6001400a89fd0286281c1fa89fb09ea0f82029ca070b36014a0f4c50b1571014e4f989fd140e16442cb8a0f141a141c2b585e3128e07a44f4816313460b6c32189fb0ae21a0c34a868900a6144428589df14160bdc56740538b2e283416d89fd0b22283c28383c70c52277c02982f7037616445078597141a15ac27885710d0a1a0c33f86950cfa17fc34484cb03ba2b3c2be852104b2282c2d385468c532b0c4fe41e9940e07d44ef8511140e16445078597141a15ac0df81e902c60bc44d182db0c5215c44fd864389ea2a622b8c4f108d615c2314ca070b2e28340a18591141e15ac28386830d2a1a241f2857e8bc727cc0a18a0707ea27ec27a81fb13be144428f8a068baf1a542eb403f89ea00fa2dec69d0c520d3a0a1ca070d1e050c2cd806713be016c264c94703f627ca0a1ca070d1e166c0a140c7804a047c063806e828727f40a180570ff626ba0a1c9fd128e27cc56b89f3078e01144d785910b2e283c506850708e20be4192856b0c85031e2e486950bc61734319864f0b961a5c2de83c707ce050c26480c700052b5e03181fb13bd2b5626f854885df11c417c82ee8d1f281c534868e95a706fc334468f8d1e251c503859b02ba26bc4fe87fb93e616442cb8163141e283417689a308e20b6c3fd4ad187920f82326c4cf0a91190e32686430afd2b3e2c88597141e28342d4856b0af92b361378a789597136c26e801e9413148c2a286918b0213a2347ca09140d19ce31986908c8719cc34745bf8b7e190a504ca6913fa282428889df03f62b12504c59b13e607ec10689df13d206fc50481e695930c540f44ac78a461522562c59b13e52b0e5048a78807f0f2401f4ac18bbe17c255fc22506c92826504826f157b282c21c8990807f00fc1f04abb837e07a2504c27114f113b61d484c10339091e002801509fe0f8211fc247047e0d92211ca610c910f562af8a08816f092405b840d084627ec01483d489d7001400784eb141213b412489fb084602da55cc43914152ade0338a6685df0c941778144956b13fc54c42ef85de192a192c50708e20f9a191c32306b20c921f4c3cb07d10bbe33f85e485db0bbc1a982ec8cd3019c3344ab3891a121c1d185ae94f7161c53d4535837a00e40e745338a6a133c29946098d021822188c21b04d1075e28181d6861b0c44186836483d70e841d281ea95630e7c18e4aaf87360ef2556c07b016d2aae52b83650ada0b3a554c0df043e01ec12a4631869e18ec31846238d26188a0c3c16f030d2a9e0ba816f01692a9603d80dc9547070410f801e95430e641dd4a9f802613a254ec5170a912a6e0df851709d1049609284668c8f191c34a85c88023004400bc01701b92a661e4803507c12a5e1e283d4952b1a543234a93878a13b41fd83d4817b13041d485b0817302e400380bc88a7114c0d581008a9b0e842a64a9182da0e440648194951f0e742d085810b5d06760b8819c951b16841ce85b0951711dc2e085f29513208c2db8838878706f4019850105ca07521e0c3c306a20f02543c03f07b92a161d385b2950713dc28f4a81837e079a53ec1bf14f929fe0df851b03cd29f618981e894f70e8c2d64a79837e14440f34a77859a0d922d9c5a10b6529d60df81e291130f240de8041003d1a1e20d845c8b7f16fc34348879112221c24d4a738a0601041ef4a698a1e0fba040c17501010fae1e583ea8bdf29a42f74a718b8617d2537c5a103d6145c28c85b294db14640f44a6b837e07aa32cc65914d31a7433a43ef87960fba533c3cb0a360fba52fc16f14bd29961bc83be8ba71a2c2e94a638d3a19622f0c67f0bc1298634b863c8cd3146c0f446638d3a198a32ec5df0ced170e2e1865c8c0b1a6430246658cf619a22e0c5c10cc9196e31186930cb5297e2558379030d28fe2558a3e8b5b16842d64a5d82e205d406e4a5b8a4614ba52cc33d1481295e0e081c306c91ade10e82528c2f0e1430b46378b86177408045eb8c6e177e34c85ea8b8b17142ef419f81b2067a30dc6990c351ad635b86b5003d2956232847694a70b14528c21d06f60d92527c37d149b04dc0c24a4b86f60af4129461785860c0a2a6c171029a06722a5c0830201038e2a584d70a990386070800f01c5171e2e38616949309a435186138d02184a306c69d0c19291e0b8819e948b18d4521c69d0bdd1a9635285f78cf617da34dc69d0d3529061ba83ba947f05bc058837f030d28f60b5808502fa04042f586990bb506160b78184947705b425983890325) (q (ReplayFast.packedGroup 6 0x29022f0c03d039d175e19c83c08bab13dc0e845cf83a2073c26680051501151e03283ea8a430e5c19b83bc88a702240608289032a114c282c5b10be9140e27a851e82430484167431b80be0c6a278c2690c260f3a263c3a909820f7a016c46b005912162e1850885b7017c16d446f89b22b52236c03903a511a628081d0886300f421844478a4e089a0f3c4f50076079a218c4f705c60752217c50f0a3d10a62878a82884708f41b241b78c8e01ba065c0330a020752046c2c5073e0c82026c4f703a500ae0c68077045600ac0268177011a173c2ea85d70a8e032c14681b68823140c0e943e78066073a1ebc03500e90f1609b837d095606121d6c429091610ba18dc2790a2e29aa16dc2790bf5089619b83ba83bb103429641b98c120f3a0c7c22509d104be26b852c823f0e6c1df40fd86aa061a077c399077901e61d480518982291a016c4f107ad000e02380030c2e058c0b3802d12f225f44c58051022226241d7861f1326165c176899705b60f043f74051805a192c30b8003005e01e44c38047131e058c4bc8167131607f44c986010286165c27a82ed132e01444c6402d82ce058c3258617000600bc0ae804701fa03bc0888435135a26844e089f1031a18bc016859705da281416d879c81df059c0238079086a26b44e089f113ba03cc0c682f50eaa03bc3ae40fd82ce011c21a89ad13fe27044f880f3031a07f44ee8059023e044407e412d8736066208fc75503ba145c2ff40ef8742066203cc05900e900b602c851103b9000e0ae80470636058c0b380ef0372192c001887910ea25944c6897b12f225f44c5898f005a264c2cb899705da014616d846b0ff100b60288177023e103c01683e70c5211b4237863f0c82174c29085e1011e024c097812d086201e41b7846905aa121431883ad031e06da001c0470c96000c21a89708007011c0ae831b02c606e4077864b08460f14208804d00ee00b420784351342193c08f808f0b9e174c001863f098e2a5a211c43513f106e607781b90c56192431641b98c96108c21a89f912e22704327802d081e01dc0c6808f0baa151c22381b8884726b41f889aa87cf00b4282862908460f9a208c43513590c6e01a8617082225940b18167156a25e44be898b132e0bb40bb82db0eea060c255831a8823185c01a80470c96058c0b38ab5086a0bb44b889c113e2268450284110bf20b6c0c184ab0fed193e4b889c102ee2682325c05b07d5192602d8a688c87144428f41a18982068231ec407010118ee46488cb093518ce279851e8c5f27744f881f513cd18b64c783f11319187e2b4898881fb187c4f840ef81fa25f407789668c57264c1fd898c8abb15a42ae8a128c53103c5494411881a103c20889f9140213ec189461f93ce083c4ff45f9864e0bb44d089710bf2281230ec095003d185e22480468bff18042ff40fd81e603f44b24601886a10cc4ca45ff931e10dc50145fd84e217ee28b8a808bf305dc16d87748bd70dcc51e41dd82e207721e3c1bf14dd079e1e481e6864b0f1c192417b82d605ea0c8c16d032106560b6819482fb05ac0be417f82d605fa0bcc16b02f1179e1948616832f05b40cb419382da064a1f3c3c707cd067e1d2819e8b57167c2d545e58c7617e22f1c67b0cbd177633d86568b9b18cc2e645d18d0219522ddc6810ca116c634085dc8b5f1a4c30e457f8d2618022bec6990ca515be34e861e8a8f19fc2fe45218d1617ea28dc6970ba1000e34a8002890b19c424245158cda1212284c66f09090d3e317834e8a0f18ac1a743cf8c5a0d3a001c5bb0005075e0de81d6824b0f3c09244eb897a2a42233c3c9150d102e0318a7c87db1444541412782e6049a1f0c5a30add089e0e0822687bf16842d743dd8b4216c20f2c1bf03c90f6e1e6840a87ab06b451d418182de06020c1c16f030506260b7818883ab06f40ea41d1837a07420e9c1bd03a50c6e1e483dc859f070c1674315879e119a0e7c1bd039d066e0b8819a834305c40d0419982e20662189c3c907bd0c2e1e483da83c7018c0f1425780be2b3205ec5a1017909461e48a7283cf10741ef404f803e136c0f34047808e057402740b7828e007a029c25106aa095a027c053008e013c02c89af00a2299c4fe404f935e277c0278053816e014a178c05b05df14541f740b782ce011a029c053008e02dc02d89f303fa299c4ef41eb873e294a05bc1eb016d0966185836483d7058c02341458216037205bc04702ce27cc4d1805313fa141402380b707e627ec55a8a0d02ba26bc08f8145141e0bbc023803513fa06fc02c851900ea079c0f5810b04b105162b582f908e205142bf86730bcd0bbe0fe89de816f011c05b815d135d07ae4f98053041e27a20f1c1bf063629b205bc9f3134627f4023811f03d6283c17789df00b2078c05b42ef83fa014a0f1c9fd0a32078a0f5c3c705dd078e0df83ec83bb06fc0f58198816f07744f4404780a6251c10989f3016e012c02389fc816f07744f48053128e07fc4ef81bf016e019c28d81e704e20f8205bc053128e27f40ff89df037e084c4f981dd13d20c4c05b40c7837e0c5428c81e4816f251c029821313e626bc05b8165134502de4fe81e3016e0bc450740b780a6251c0ff89df00be264400283f9078e0c942388649018e1a5c074863d016e25ca178c053128e07fc4ef81bf0426) (ReplayFast.packedGroup 6 0x12e0008523009613bc0db4027804e008c42e45458a0e15120dbc001009613ec01081b710a51bf61fa82ef123906de29181f70406083447188cd121606fc28b84fd0e0a1bf400684e88097000427d802106c60d5c12684fd0e8a1da43c3886b0096145c0fb88e280970bbc48e804b01ee008c426892f03ee0834471890b081606dc450484d8b2a1f26106890a8f0f16440008523092a0d741ef850b0a891da627d800106ae0d8c12688530a1613f428f474582ea05cc44482ef0e5a050c429472d8e5a0fd40a1891c8e5b050c48b4703909e0fcc426464581fe03dc42d44fb8ace0082086c5231535013e0f988c28043043447b886109f619144798021109200d402788f08043008410983f903fe012c47688d703d2240c0af88ab113a03d40dbc1b70649191608688f70c8a1c0c424464589f6043447b8033118607cc322470383fe191653388d68c7f072412644fb8c7e043447b8001062623c40ba817309f6007c1e588f3009f0fcc02744fb821a23dc0de88c3037e07cc46b404f82e2013a189c4fb08360c4a31fc8f5021a159447b45d3881e0fc439645cd8c660002298c4270a6113be279852e882705cc0ba8aca821b0004319836306ba05d40b8850b0a22143c47f827d11e610e44b2404f8d3a22aa000c04f021a00044788041006a230c424820b040e23dc047c59b11d90006086886111f6013c1ab836304a6126424783d109de104c21687690462230c01e888d00662124010816f011e1c0c54b863f0c8a174c2e681d10a0224042358787010a0002381c3ff07ea1d1447b408f8066212401e835706c2023c1ff88f70b36165c175408f807a2234019884900422a5c31f86450ba6173400080f51155000603780010e06023a3b4c48f09320f44216810d10c223ec209835706c6094c3e4474594d223ca381c17711550436027835706c6094c24c848f0ac621b4381842d12321da442a8033045e043448f8745110a25c4491840f07e21f123a2c031112e05bc07688b902ee01cc3a2410d85de158c4988a690219221e0b8885f8d3a22e23b4c56306ae0d8c12987690ace24a23b4c203119e13dc0fb820d03a223944868511066a2aea381c041006a1b7c46746fd86c2125c0f482e507c11ab646383f5119115464c38118845b05d40b88966809f0d5c1b182530e0a013a086c5571251013e42f835706c6094c0b9835d02ea25ec116822f0e06013c13f827d037e007c08686ad0aa221ba356c4130ed10436117816f0d860f2443688cf1232021c20786ad1246043436fc20310a9013e117817302ea1bf436f893104ba23940df804e8dbf1bf40ba817101ca05cc0ba825f037e007c1e486de8ed30f242a8891a845f08bc3b4886c845b25ec42f835706c6094c24c817306ba123c0ba842d0792007c0df827d130e097c37e822f045a21b2117c22b045e233a12fc88704be096c473488789321254247849710f60974443498782ea05c4072497b90be0d5c1b18253093205cc1ae848f02ea05c447d886111fe230c4bd8231085a0f2400f81bf04fa235c37e826112cb039443e485f86ae0d8c129849902e6123c0ba896511f6218442f88c312f610b41e4801f037e235c26e84d503e6147c47b497b918608c40b981750e06104c47883c9003e1354189485f86ae0d8c1298704845b217c42c885d04b608b437e470582e605d40e981bd09a6007a381c17302ea1c0c382801e8dbf05c438286df01922204209885892f325e40f68203108d25e646081f7108925ce4b9820503f223024b9c8cd03da238a4b2c56312c925c60868a5c92cb0d5c1b1825312ca05cc0ba88e512e2007c0de897292e30d5c1b1825312ca23944b8897383da233a4b8c4d303a5259e08680da92cb05cc0ba81bf003e134c2b1896503a6233a4b2c4d30a2e081428f89288dfb05cc0ba86fd0df6007a3b4c22d10b906d60da876885cb0b940e84947811605f2465c4a3036221d243cc3a1029a066211dc5c30ccd08de11d8345046d21d61b9808502f91d2e3a581a70ea51da60d881ab0ed120a623083ac8d3b1a743d58819035a209a3fdc94b142207fc4f1469986fa1a623fcc3a707b91fde05381828a7f14fc52485aa8fdf14640f2479d86f21942347c4bf072a15ec347477586ea1a223aec05f14e91d5610d81db04c91a961ce83bc8d3b1eac1a1864f073a0ef41bc8827034e1e1234cc1370301193e32788288d2f13f40e9469581921a4e13485fb087919f61cc867c8d1f05042d586a5032d1a362de860304691a2e34182688d130cfc1de468580c629d232ac4fd03a1141e2c383de879f0e340b68507079e188c30986548d0717dc30a4681853a071c11a834b05bd19fe0538a5e8cfb0ac452c467b84360a2c11c4417880a105a339c2b3077d047622d811c89170dfc0528181026204d42fc848b00e2007c551865302160202338c0a1012e007a337c5cb00dd19b631185f28cd3145c0f2465f83e2286232bc1df01a609ea329c0a50ca51956180818d04c5194e0c08253049a04d4329462f897a18ba329c4fd03a919461a183bc8c9f16d44134649826e0baa323c3770bff0ab42ff4641880a10f2318c343078118be06481968c5b29c421e4225872e0892315c2c303b60f3c314c61304c9187e1ce83be88ff11fc20b4617856217fe1cc83be8bf7171c33045f9814a061a198c3970662))) (q (q (ReplayFast.packedGroup 6 0x21b4084817100920c9613980e08093012448f42f1804621b401d80b911f604240ba817100c2036c20982731262140c2aa8928817303e4467802310da11041b183570506093c05c81070dbd02e624c816f091e05d405c80b30076109207fc03902de05d41218111016503e6443802310da00e407c80ff10aa10041fe8929123200fc12384f7028b0d5c1b0859b05d6075207fc0f9004621b401c835706c2016c48f83f707e224a448c84f7007e091c0ea816705d503e6011886d007206f40b981751112007c1e5891907e2247a049c3af1109012621989308047020c07f88850092008c19888e480930bc40a2885508821264247808308560ff412889188047051442a804903b2008c07c80ff110a07ec116890d0126018402e891f114601bc2e48a95064a164c49a409385e210c444b84f7028a215401180f902e605d44448919081e22e40bb806f0b96298428d802d012624cc11482e485e3051442a88cf05e2082c494433180be0004115c26f04550bc6467814510aa03fc442820311f6095c0f888e4828b03fc442808302ea05c402a8145000109f60b9817510b903fe07f8855086e10d449882f1123d09760de825c81ff020c19880ff0042019c1d740ff866209f413880ff075f10d448f433191ca07ec116859b121909f621b893084bf104c1f7425d83e6233a116c8e503fe24a2115c17502e2017c07241b791ee0fe4479416391c6098449540ff80ce29fa07dc8d3041624aa07bc0f711ae084447140f783ee07fc47b40ed841a2362025c021000a2124025883d00be03b41ab836301ee094c026897881ef21240db80ed0042012c41e805f108e21240fa884b0026005428583e081db21242b3885280970084025884f00ca21044248067108e096c1ae80bf06c609ec076404b8042012c0318841017e20ec424802b06ae05bc1ae81710232210c0c6874302ee20fc0b283bb10960ebc3a940f58e06214a076c0bf005605c408c8843031a1d3a025c3e3017e2124010836306ba211c13d806904b620ec015816f0232210c3a3817702b220fa015c02b0042012c43080f501d6212402a887c809703fc07d80f11076015442c402b804222ac42d80ed01ee21c402a88428053134c26a801e804313ec02580210a6200a2010c25f004206f40df89728053097c435802900960084000836302e60d5c0b78175045a25c444188b702c6097412688cd005608ac44a86c30062007a12ec36302e605bc1ae817509fa00cc0ea8413003e0a4415386c70d9609ec1988aba805703b44b988cd0a2e0804015890b081622820b1c17702c62252116c25f00960084000825d04fa0d8c1ae827f045909f60148971009508b612f892b0052012c1168a7f110610e448e425d9256245c1b1817306ba05d4471827d04ba25cc0fa84fd00660754485801f07860b8c496889508d61c3a12fc02900960084000836306ae12541ae84f30a3e142c288850d082609f42d98033045a093412f836306ba09f414e87b70a72234c0f688e687db0fdc1fd891280530fb401485170002148c24a835d0a8a2aea014c4ef004200a44928557124100a602583ed037e14c4000817302ea157427e803303aa104c00f8abb07960cc42e68599081e00a22ccc3cb0b3117361e58499091e109c0b781710d9e1bac38f81a50b991576010804b07da13bc2ae81bf0a620d8c1ab824d14ce126424784270052166420787c507e20fec48e45998b32244a2aec2290ad21574300456980661c122aec56904561572300c8690456011a2e9c5110c65173645a88b3086622ea277c3ed0a2217321f6c02107da174c4b98499092a123c24b8a6909dd14c60b98175079200d400f44ef91be07b431d43ed8c8a13bc432835d06c613bc13d84990a620d5c2e9824d0c8a012c010848f0c021c342138867081e0fb43ac470d86ba0d8c13d860102e605d401a8413003e138c386854904bd1d6621a88768c0305cc0ba83f110ce00d4209801f09c6152412f86fb04561802277c5d300421d64277897290df0fc448b44ef8002148c1ab83630ba60934277475986c60d743ac45698ad221aa298c35706c6174c12680010932123c1e484d309c214c2433c4351101219621a88588ba719140ba8173111212642478427037a012c019801f10ce00840b885d310ca0fc434e885a8ba705d40b981bd0066007c44485d311ba21bc0fc859b122d21be0fa890490cf0f2c025835702de0d740b888671226103c36786eb116605dc0d288910e3e05841dd485d837a00cc00f464591c221a4025802102e605bc0ba81f903da07d44908047121206f4444803308620f0c00f89151126249c23586d102ee22d2014c64510cd009e0b98175004e2224014484d89e6296a322c43310dd1666219891a8aa3166c42543e189e60d8424b852309d216642c983e087db08ac3e2404b89f60fb4010804b0ab624aa1f6c04b004206dc1ab83630aa2093400084f30096008432283ed0a3e143c0fb88e711be10e443d4769920e0fd4482475984fa261a097c4f3025e147a014c02300522192322c35706c61544126804b02ea0d8c1ae817101ca0fb413e455180421da4322804b000213cc1b1835d0aa2190c13e4551809600842a889870eb229e412f4759853a1d623c3c203041a23123b4c04b10ae156c010474586ae0d842ea8705007a0baa0dbc55b10ad) (ReplayFast.packedGroup 6 0x16610981fb156e238a02bc1710d3a14740b8869d007e0d8c1ae8917156e238c0f888cd0046091400282b90dfa2974140404d82e21a74014805700b2016c343804d0ed2082c2cd891d07ea245a02dc1710d3a015c014884b0b361a1c07a4059805213f401182450082074415f80590aa203d202cc33f0ed1015e1ab835d064e013c12280f0809f00a4018802f0ba604bc20d804d03de081c423404d8d5a2112018c20904262112017c853040e2332014c029009a00c402c80bb02e21a742e981bf0a6200bc02b804f022e1182027c04f04120fb4023404f809e248202bc05914cd00c605d802f005201340b3849506ba03fc08384f3028618cc28685b30062239c47588c106ae0d741b08597077a0ba447483b30b520b643fa403186ba1254014804d005e059c07f810709e6050c319850d0b660d8418f80bb06ae07bc46988d505ee0ef41d985a9101d00be05d816702e200bc2e9869d00b206fc2988a6700b500be0b3817502e200bc43f805500ca0372017c1670052013407f890b11b202ec1b1817302de0d740ba80bf005e015c05c80f30492218c07580b30502243c13086b10e8e1abc0bb801f0062223a079c35706ba03c61de82be8173045c48480b3017100be0b38029009a03fc48584f3005e045c0a18909017310dc48740b389e6050a017c0bb02ce227c0c6836106ba0c7405f802902de05d405c80eb10c600bc12480b2817300a40b3804d01fe242c27988d906c60d740b887510d521aac0ed82ff0e9e2444140850d141100a605d816706c60d740b8815d0052015402c827b00e202e444f88ed10fe2364078818d04b61d3a05cc02900e2059c1b0835d02ba016418e8055000a02ec1ab83bb022605140b8818d02c200ac07980f1017223d20b0c753065a1d420a2c87b03ea21f202dc90b120e0fcc482403b89fa092c0e94029804200bc014841300b605cc0ba8145003e06fc28f803a828b02ec1ae816706ae0eec0b883cb0d3a05141f2816f037605820f3c1e7034a06b436b41e78d96069c39341bb8da60694391414582ce0514483416182de05c407cc6e70d8206cc37940bb81f2174c4538167115e07d40f780ba828b126424a848f092e23cc010820100b618ea089c89b03ea07bc44e804d1131041e46681ef11c503fe07f820903fa230207fc8c503e6236207cc167115e22dc104820f0177229402688aa8173107c55340938daa068c3784065820e042c010405b849615a2027c86f1239013601980228093109c299403f89e610ba014c17302ea00a201dc97311ee013c46b40358a261522011c2450d2d00060008005006a2464443803b11ca008c442806100aa00fa011c03b11ca221c01a89190002001401188a300ae019401fc855123e0fe44948247017200fc27a8144804702fc01d88e5006a246400080050046248c1b1835706ba05c40248855009a016c089811711f609ec12988b904b610440c6822f0f21016e09f803b11ca00d448c8023124605bc1ae836102e2024c43688b9031a1d0c0bb889702c2243418e82f50ea1013601a89190046248c073809310da03ac45c4049807604fc00080bf00d601a401a8919045a143c281403b910e00d448c800100ce016448f885507f224a427a8642806b05c442f8001000a005401a885507fe0fd4494891f0376239421480b8806b0f4400080050046248c24c836306ae123c02c805b11ca247c1f98929006a013401d842d04a6045c22e403b81fe059c47d81f5121900d647288cf02ce07bc486400186ae05bc1b08049125200ec4368001006a246405d8a5d110a221c1ff8855006200cc0b38897119e22e448682e702ee03ac16b87488177000452e80351232000401d886d009224a41b1817306ae05d444383f307fe247c42a83cb05de007c13e8255110a06fc472836302de0d74498828104c21abc36280850df500d605d8855000200d403a40bb800202ec52e8884817705d40b983c9006a007c0df88e5000200ec436804912520d8c1ae80bf01d21ad41fc891f05de24c414082610d5d00d60ba81731112233c0248929006a082c42a40018076000402489290046248c0b9817502e2045c42a88b90d3a0ffc48c88890416233a01dc0491252008c491836302e60d5c0b7817502e203e4089811510aa22e434e83ff1232222401d841d017503e602489290046248c0b88093123203e4017885507fe217a07cc049125203e448f83cb02e605d40dd801f04ba239207cc049125205c407c885e812700ec04940f98046248c1fc83f310aa24640178093883a2a9a024c0231246012442a8a69123e05d40b880f90002024c48c84f50a3e142c4988439110a043c06e409382e2024a07cc0231246012442a8a6903ce24640b88093123d02e60f888ce81270fd442f40498932123c0248001022e0f5c216845c8093044c01780748047012444283af01f2008c436803b0126016c12f409390aa02e40248092837705cc0ba81bf00ce007a07cc049110a0ebc07c8441091e1264212802310da06ec12780b910a9093e1b1835702de05d401781110177093c05d40b981f202e446741bb8882123c24c842501f2233c011886d154e00bc42a80b983e2082c47281bb1251012607c88cf004621b42208499091e05d40b880b911f60424024806105e2036c212826f154e239401781f110a9012605c88fb0046)) (q (ReplayFast.packedGroup 6 0x20b407387e505260bec3d780c108aa20540db8341106200bc0418101009217642d8854f1486183431c8269032209ac1a282ee805f0df40c48a4b090e072c39e873b102a0d7c1ad822105ce00bc11e85b30cd20c14117402b81ce20e412582bb036e1e343f2824b0fa2086c042829306da05ac40a83070f5e22b4060818f040200ac2fa43078fca0a4c1b6835c84971f94149878d06da0c1c041878d06ba1ebc0c785f10bbe092c0be435d817a14dc41a80c508a212d408085d90bb6298c2ef843d08f605f2183c1b7102a1e341b6873d0e76039c1d782750bd2290c18380bd098e0d74289864c875f1f94149878d06da1cf439d834101ce072c1ae87af031e290c31a8361865a0eda1aec0bd098e00bc1108523149509d6094817b0497129c418418f820620d205dc2c502de0df4184839f06ca07ac09b833305ce02ec28088390e7a063c18f827504950d3e22883478286030c170404988aa1294024420194860304100848103290cc6061804e85cb0b94080431388a20402123c247076d0c262d08838860f050c3d7430583b61f9217dc3a90982097a0afc15f0339014606b805085ef18d4521814285eb070c10c409186f60e9434c8a4d013602ac243848d0122098c00f42f388a2272a178c49d149d08060b68a430c1a08042de41a1897e068205bc14b016d07a6309826a816302c40f442ef85ea0eda174c3e513a90b9605f80508397072c2ba82ec85c318dc2fa42d9828212e41db8a4503250b1e1c8819484c705cc1638a5081b3098c1a5830881af036406b4287839204e4176424b858a05bc1be813701760b9c280818f03a62a1401c824a820703041c8810284fb076c4e242618c1217b2015c5f70c2618d4015425f8d320976523807b02c5096e0318a80849f13042a6424b890e0622124c3c700be0142123c635148613aa117c32d142d035e06b801e845b04cc00f422b81861e4a10cc2c7003d08161bd8a5114ae0b24274420389d60e44345420184c60bec0c841e9895606220c7c3a70b4216342c58a57031e0d920f0c389070a1e8a0dbc387036d07763ee828f12fe1f74405875d03b60a3c4e141d78186260a0ddc21904a906de1c287d8834303040ca419f81c225fc0bac0c501861e620b1c19d148e017406f4161948a0eda0a2c37b05c2108a0a1c0c3097a0652097c4c7006a02f2089c4c1075216ca083c54309d1040e25c819481ff050425c819281ef13a407b81e1063d03ee1af825481ef160c2c484e881eb0df40c240f38722114a078c067091503b61cd867281d712bc52a40bb86fa192205cc37300ed02ce1bf85f8812305c40cf404180821042047c04103ad01de254894680df129c43a403b895200ea033c0a50d310196246818880b7161c19040599516064a02bc1950a0a040a027c2a30bd501360a683a10639012e1cd8650809304042ec85db148615f423f8194808b12ac0c3403f88c2260a01dc08702f900c62b984e8805f1614348402d87520682015c385050e086c1db834f05e6098a014c4190842126a013c307068e0c12012c05d02a9008e00a8a9e804300040118027005203dc018802d0042019c0138029006213f40168021000a074c114802f03aa0b8c07b805f008a00ac01d8211112a21ac441802500ee247427e8439086a24ac49085230a5a103420d80910e5a146c337403b804e00a407b8031005a008402f84fd000a074c114802f03aa0b8c022802b036e23cc43e888d10c201dc21c802511fe01bc29185cb0a3607740484031806223dc10588c28063084410188cc8053009c014804b1092214c0168205108900be0178213042223b2017c7c911ed009e3198027005a00a402585110b3600bc07688d6805f07dc0fd88ec805b00e401d40278052009c4248845005208042a84027804e230c2cd8786804f081c101808e8047000424c8027091e008c0168029007e00bc42580310ba6214a017c029005a00fc01785d300b500be014802d007e174c017403f8172211442381ef109500b60138029007e166c016403f8932123c011c023048a00e40208048805b00b4115804f0bfa00fc07d80f1086e0132027c02d00ce013c428884f086a20f2027c0f101d610d4026c0470416248201fc851107a10dc42b402d80ae0194429402781e600fc026810f022a013c27e8023048a00f4013859b0b2e1d12013c1d105a205d40b98889004e016445888b7111607fc10983ff114e22bc0f482e5117e22f42b5802d0b7e15c202cc1710d3a14740b8869d02ea05cc444836302de0d7448b886b112a220c37e83f502ee247402c890b05ca2adc4968163050211ac3b8404f81e600fc026810f0176015c05985fd01f6013c4418ab7087203aa05dc0bb007d03ce01f800500460c4c05d817100ae02cc033869d01d60fd41fc891681e3220c105887681d7247410588c8807f00a401f88531086013e0b8851d0d3900fe014884302e213cc2cd851f10961a7401f84d7009e0914297404d80520134421804d01d613f40118245007a074415f833f06ae0d841758597115e084c45b40eb809a02cc05dc59b0ba602e605c820703f6230205cc8d903e22312059c8a5041622da02dc90b04162312017c213005d015e02b88e303e2233202bc1ff04162302026c04d00ae016a032c84703e6211202dc1710d3a00fc014851d10a5015e026868700ad) (ReplayFast.packedGroup 6 0xe74080877502fe0c74048417f807e0e74080878d0fa2091415181a30f5e131c05e84c100f215e429b854d033a02fc40a813f02fe1f94119c2150c6105fe161837102d6086c1c5826909e2183c308847d0bbe1814311817f04660b5c181431d807e039c1378630820300ac40382a900561e343e8824506e2071c080896b04fb14d44de41018fa200fc073826f02021eba137c215057100fe01f8838846f107c023421782d605b43b5403f807e2a22056c4ab026a02b2106c20d035e06a43b5420d8f02068c3d3403f868600fc3238377077a0e6c1cb87af042e2052042c137041a1a6201fc343007e02143d781a30f1a0de429083bd102a0e6410bc7e50a760304347883481231e7c0d18776807f0d0c048839b0eea0ef41e0837905061f444038245102a20d41c784b70af6071c19585390b561a7c35086050afe08dc2af803f042d024607383370a420f041a9826f0571021641c802b100e2a24154808506ee02441128815065609f2048c08506ee0ab4290804b012109f61a189c8820b0cac13e40858b6e0214544810507321e72082c37901ce0ae41a48225012102160158807010a00ac3e88823048a20540e3832b068625b429a89be810b02144118245067214841e0835304de04143d7426f809a09bc43c40858056201c15480e7057202120c1c53b043618aa042c59f00561e343e888230fca05ac1b8821b0a760e4c042862b063a0ce440a40ad815a060a1a4c379023d0bce416852b0fa10786073845f05e5050e1b481e10f5e20540a18161865205820e2c1d500a506ee0e281ba868f006400980da85bf0ddc29042d5859a0c7a169c2c305bd09de29c853d0fcd09ae165832082f30ddc1df4085810a05ac0bc426181861e9a10ac0bd04e601e20bcc21502f106e61a9832082f302141b9816b10ea05e423e82d705aa06e4119421586de085203bc67b04c201da125c273057501f613b807c842b17a42f685bd0c120d2c1698232829b21e40a6824b009904060618451020217642ed8a430c0a050c1a48232820b0e5401588070fa2071c1548105046e15841a34105872a12fc15486030c0e182c521869b0afe17140c9813f007e04142b28559042a07641918579106a12dc2d5426784d60d24133412b86e2129c095817a863b201c18e87d1048a071c4bb853513c903fe1c680fe80ab015406f43ab87561fac197880a87570cac19687f081231f9441c839305521f94028883901221eba17bc36b0469041e2a0810681df01e41d283bf04e602f2035c37d01dd00ae035802b10450bbe17b83b683a7074c01982e680d70cf403540ef826e0bbc34c406b80d60dd4077435d84e229ea1a2c223013a18f2152c2a505361f0218ec29b0fa10bee336830083a70b9c17d81d281ef0b142ba857301ed0c262d28abe856b0ad4031827a807300dc01c82ec856b09fc13d82758a2e2aea035c275066a0c2403541dd8752097203ec07d088d01ae03580e700560ad40ee4309867e09d2183c1d906390bbe17d846d05cd09d617782750055067e073819e860b0e8c28342fb85ce140417542ef84ea208a101c21b04050b9625d853e8473098411c42e3896a298c331829f887a120c23b42038a7a080a149c261046509d6073806b05720f02125c05f064109261c883930f6109163e880850f1908be4a789410412254a108c15502d1016625c805883bb1f7406281dc840308044f5865f12b1080610081ff04162762106c24305cd081622f89ca8403250c0f9894c83ef03a44b641e98926026c04041a1841a08440fb8a1e8323067402e8a4682770dec09d80ab030105161af824c80cb0dec0a2824305c6019202fc51900be2a020c7c315093503ee07d820703f626ea07dc93903de24da05dc0bb03fa07ec49f40bb938e084c49c40b1958e2aa2036c2c50b0e0c7a035c06b10460cfc035882306f601b41cb83bc80db01ac41183c100da1ebc40a838d00d6208c1bd8283055a1f9402880910d4a20e2048c0c1034214ec0f485f4811319a43f785ac80db01ac411837b155d01ae1d5802a80af13041d4824880a30c1440a402b8b6e00aa018c1cb00620bb2024c37b01f60b9a01fc06d104d00ae01583410612039c41c83a7007e0b1405d85870f1a0c840a7814d0f5e0e240a180c30be201240f58a5d10e100fe073803f00a211443e883c5105a14cc22f852b13ad014601f813706fa20541c2873d0e7620e401580b1012220b43d781430186101422284bd055617d42d885c3020210f404185370312121c3fc403f902a0e140158839074e1e3401f87d1053e021402485db0be2050c3d7845105c901263e885df00de20c201fc78d06da20541c2802b10720e9c39e873b06820c24073826308a20aac02487af028612f406185f100ae177c035827502d2055402e803e80930e9c1318341009215d4143805080930e9c0b880bd0a861504102402b868200ac16288390fca0e8c2c38293070e20d4190831f029a07643d780c1020617d4309826b005f14dc53d402b805604dc1be81b701ce20e440a87e5052600bc3e8836b0436012417d87af018208042ec86030202158433d4049810602240c484ab105900be3f28293102a04dc1be81b70682039c05881cb105a0bec3d780c1005e14a429684d70a4620c402480830312121c1ee835905ce091418281e5045d00be09b837d0162)))) (q (q (q (ReplayFast.packedGroup 6 0xa1639b83d30e69096622786aa83cf0c3c12c40f983ce03e213ec775027909be1bc818084070324101426187521dd2128c39d07bd09164df89c503e224f2121ca330766275a0f7c1ef12a108fe55783c106ee0ae211bc111075908be117894b12be07bc4aa422f845e081c0fd89e2845f27dc0f88a20845b0f9451b422b8cba131210cc3a70b59083e064862c841b0dc40bd406d866a01b203bc38d00ed07e61bc8aae81db0ddc07641f786c60084294835704a507d61c5862a83c30dbc34041b586fe194a0bec37302f906be0e480428353030416341a386ea2a820c1c4a30e9903a60c180e8807300e455641a184a20c2c23384ff05d9067e24f881c830706840c181f9041e253a0c1c1a112a607d44ae40a38146007a0bfc4a3093e1e220bcc80d01fe208201bc037045905d61d1858b05a9010e09c804282cb17bc0c94143828605d40b281f3041608ba0bac143042607f41174165928a07fc4ed4143828605940f78207045d059650f81f112b9050e4fa89e103f62522074c0e9142e2864109894c81d303a44ac81fd12ad03a60ff81fb1455036e0da874b036606b43a140bb8942206a058ca5704320d92022c0a7008902762578472810b04ac56080fe80ef12e40a0819680cb022c295807680bb0b0c10d88db079d00c614280308083181411a403f871e0a741b7859f030500ce14e853b0ea900c610d82648057010432a80278a6a0eb2012c0030235005e02e8348802300441a0802501ce00440138179005600cc1e2845f08a20aa400b80e70022009c0bc802b00660df45268487026e1a64032803f057a0afc04282430ff2070c2a0854300610096008803306fa29342438305007d0046013803f00220e9c0bc802501ce0af4154819e804b009c0bc8024802f039c40a80b1106a1e9c1308141133a005c4d8401182f2009c00880258162208a008c20d006600441548025147e0782012c33b02f2039c15e803f14f6150c2a08271004e0c942c380bb002305e41548027006600fc07382bf013a0d4c1aa814302ea06a40e38165102a0eac41a80db015a073c4f280e90b2a16b44f7854302fe09ec4ec801105fe00944d4417f95a6102c4f38471135105962c38a7b067607dc18f817f05b626220a1c1790552009c0a1833b007e009c0bc82a901ce0afc04e83530b0e29ec0fb831f02fe0b6c4bf409d82f20aa401981a3039a039c15f802702ea06a40e3809d0756279401f816502f20aa407382bf0066164c06d89eb0956157c2b28187046e27b20d4c7c103521e4a0bac7f103521e7a074c2a9004e00fc07380e102ea02240288998813b009c0bc81a30066019401f85a102de295c01981cd02f2039c15f82a9004e00fc2c3833b156605fc0c38185006e04c407481df154a007c04e81ae83bf053c0ef832281d30aa401380e701c203a20d1c1a3041905961ef848702ca0612106c1790552009c0a141a382f2039c15f82a9004e00cc01f858714f60cec55981f702fe067c0c3897f154a09e40a7832282ff09840bf822b065e068a0fbc4690baa16720bcc34302f1073629a85e10301071627984f90b3906be228845f133905fe061879e82f300fc019812386f21a92011c347004613a2074c0e708c211444ce40b183521eba048c09106c9019637981a90e4d009e01f85a10066130439e83a9033a01e4263816f004e0df434c834114ae01ec05b858f0071009e019803f0b42131c05e83a900f2130429b806506920aa439e819d028e0244058837f049e04fc05f8579004e150406d80ad0e7605fa013c815055201443f282670c22188c1d58026816305bc52b83650a4e02c403e40db81ce14cc179845f08a228ba032c03f01ce019413e40b182fe02be05581350301024618c812280cb00fc26380bd0a260ea4260803302de039c1bc8aaf00f2064410a805d04de0194058405d898e0de455783a90982067418b8079017a05bc2d0812306ca01f411f8157030100ce01f80e7012200cc122820d00ba02bc06d82a90982153405e80790636131c1d4819d032216040bc800702c603a40834179828e144c05b80d702fe2a8c03d8ac7099e292c0e240e9839a05742c8820081b709140738033041a09f401f40cb89820ea40ae819c815f1b540d7872480bb1b5c0d787268067036c15481f702f20244019833b0285005e02e801702a900ce154802b007e039c4e483ab0b0e29ec0f080cb054a26f427b81d5000e0014057803301ba25ac49d80e912fd0a96154802b03de270c16d897f04c20cbc40340cb939216744e68213041224ec06589bc82f300fc06d84c7049e00ac1d582a903ee16544e440db83ee024401f839d02f1008e011801b01b509f610a82bc83ef0a0c01f80e7048a0af410a8143067600fc0738245057a0e9c141809104fa131c2d6827104e615042a18143017700ac18f832303860b340ae82a5048607dc05d84f709d200340ea41f7930207dc49e42a581f627144df81f102ba24f213ec03f01ce091415e82830b0e08540a1c02b100e050c4114269859e0d92122c343007e02441bb86a48347071c4f2417f81ae00d2091c123020102460738091054a0afc0bf820d00561f44122880712d6071c13e417f8122068c01f80bd098e024401583a9098205c42d080790a9a067403e814702fd068e3c681af104505fe1c08aaa820315b41674091807e) (ReplayFast.packedGroup 6 0x81206cc1db04ce036429b85790279058e56088ca806b0e6c2608251017a132401a816304ba133c0038ad1105101ee2768147073613040c88079049e16840b882a900f609a412e836504de048408084d909be044e2a48112855304d4055826e84fb0aac151829710421f3c32387e284f3168c53b41bd837a2b4203ac5ed0b6201d2106c0d7068907ce2dc882083db1e2c3e784a308b20cc20e5c39d0d1107062da883682771d7453a8063025901ee09d869900f602da0dfc4bd0a7a03242758a7104fd06f6004831483470d040e54199855a068a0c3c0dd017905d6158863081fb0c3c05384ab015a04c407e414b8292053c07840fd830e0d440b98199058e052c07e80b682e70344066801e82c30e9406b8198822302dc27640fd892603f200bc2ed002d043604381a901820a5c17040fd81e203f4040400b801605ca083c00b04f903de005810c81e3002c10640a38016028a073c00b02e900de0058036816f002c05b40e5801603da06ec00b020d035e00580d68127002c13c4023801603c200fc01f0017002c3188022809b1fec00cc019144a07c44b04019841607cc4aa400b8016024a009c36902c1002e00584e309ba135400981bd0032008c15882b30a9214bc54680bd0e0e121c249849501ca07041ba83b9009a045c08880030856071c38a86e105521c22026c4d509c614bc0df81bd009a0b52049c30b0e75013611787070e76039c37a804d034e1ca433f86d8809b1cec0d686f48017002c011c7290b721cea005c73b06161aec27184dd09aa139c1ce800b06ee0ab40e081ed0e2205bc01186f501260304177400b8d761cec22c828309c6135400980190a5e1c1c18986f50356002c38c838d01ba06f41a780c300990c4e0b881c100f20de405f831d0db10c2e2da873e85df21c44398a5685cb07240064185830a06720b9c17304f207da07bc33501ed06d603381b48597113c17742038516080a079c4b301e5016e19a805a81b30e2c06c40f7873e03da019c38b00650afe1c982e481e706ac079428985120afa0e1c2cb02922ac20e0c1c1038616841ce836485ff0e9c1b241618712058407f4093812606c40d586be85df0a24062831c80770dc401d42bf82ce030417042a9819214f4221899e848b14f434941ed82e207b2118c595098d07b62d083a914ad059e25981ab035103ee0d3812a81cf14ac399407581860c4a026c97d04622612005c00b009a0a6c07380fb00e9039e12280e7066e0afa026c167009a1b74122828306660cdc37f870107120da4177404d837e070c19d804c82cf01d415480fb837e270c0de89bd03e2059c49d4075837e06f44df89c503da2722005c0e70016004c0de81bf00ea03ea122c0e7037e002c00981bd00ea091213fc4430c81043606b8078816b09fc086827a801f003c00280b485d70b1419982ea85f312d422582f587ca10fa174c3a501aa0662173c4c106150b5e2c2854304310b3e1f28474841f083c27542c7948e0d440c342a5875a023c02342858356059213ec149029e028a0b2c4b302ca1312006c00d05e902c600680b0806f003401b40b7801a02da07bc00d01ed041e006810681af003406b410d801a043213cc00d0ce103c600680f084d30034551401f801a007a12cc8010a561eea11bc35f06aa0b9a051c00d0132028a106c00d013e18720bac00d02ea041a046c3330119075606a887882bb0874157827e827b0e742d6400d8e7a003415241238762274207cc2ad0c3d01961b9806481bf035403c409d889a0c6a02cc22704d1006e23c8058802b08ac095400d802a0034142401580360b1c00a801d0dee06b4395401d873a1e7200ac01b058e1b6c0d386f6801b006c16384e109b6134c00e8015001a13941e48317013a03e41ce863106861dd413e851f056615dc2ce852f0b0e084408b8236813b006c18b82c7089a1ce406f84b1098a19dc2ef86750cc6290c27084db013a03fc091854914f60c8a091c0df0962131433a8a430cc619dc2ef809d01fe136c26983cb003a003438d833b02ba1b3436883e508ca048c364813d0a3e075428e8259134d057619d84c50cf216ec33b85df0cea198c521801b02ba1cbc1f2820d00b619f409f83d50e41083638b820d0e2e1cbc26d84d30796003428f81d50a3a096651882d713fd057619d84db09a60f2c00684650256048c38983e50a3e075428e89ff1462081c20141238676006c02d867d027e0f5423a83e50e390276258801b0dda1ba436083e508ca04ac23a809d0dc604fc1a0805b05f219f42dc86e681bf128c24f86d08037048c0eb801b002a01e406f83a90982057c0ce815d017a085413c80e883af1644263412388c2005400d80dd02461ae4377844d0356075a091c5b908c209642d382cf0356069c359834302450b3e226873107960ba212cc5b908c2169c1e586e70d560964374834307ca0b3c0d889d485f3136c1e580150dca0be417f8a6b14350a161e583c90e721cc41f2828513a50c8e275870a863b128c0d885ea863717bc26242c789c2136c03c82c701790c662218416862f138426983cd079212ac053842d016614ba187c4ab0fed016e16283a300b50c2e1d4816285db0e6c3ba42d581f60912091c6a702461af2167c6c102461be2036c3a300d90b360d884c4858f03542a441a3867a068a0c2c48703090a9639e85b50e81)) (q (ReplayFast.packedGroup 6 0x1864521856f00ee0c0405f81d9050221342a1882707d214740a5401987ca280a000c001058e0acc158853305e6038c13b8021142a006440340218baa0f9c2e78a3912c607fc513400986a6049a002c009000a0552000c0910002000c27680210566037c29982f300f201342ea8257045d0136063804d04b613340e84117845e15840f840918462000203ec10f00f1016627683a902e216841dc8079098e02f4003c07d0121000e08580788003008415982b100020f9c0858117000e000a000c021056601642ea80010a660bcc158822f0a22079412d81b8818f050c06381fd04262552063ca2503f62582026c04d018e081c1048960818f257c1058a3480b3000401082b305e614cc1588007009a07440e785e1099a133c00480050a9204f42c38210809b27dc5088213129500062cd802105660ac400383b905e614cc00083e70216045c0014007800e00660e387d0800f1ffc169879e800300041ce85a10032016402681d1039e133426780070a92089c186813c80b3168406381e7027a149c54e40198002168404480190ff607440e784d1099e001c0048058828728d44af81ff1441046e3c980c90f69017e08d805f02850756084807883a70a9c14887dc81a30acc1124037816e1224243819d03360d640688173006e049a052c1d302d1023e0d280a4804f023c013415387ca28a2012c1bb004905460a98151014506fe31486a28377023c32a842c836f02fc278418188920bd20a5c3e513fd04e6064853d00ee1a0c18840b586be0b2405a412187420532010c02110590356157821d0369008601085a7058d02e6157821d01a902961b680b880430084411407b94e201da010c139004220e403d82af01be1ebc22180a502421e342b181a508b6272a052c0df0f5e0abc10e85a1036a0a9c3c681a5115607aa03dc5290fca0a542a7814b00a202943d78079106a02fc25a82670bf601ea052c051065220543f280a50f1a0db40d2828d0c6a290c07f8834814b0e1c1bf8067014a06dc40381810c4218941b482c30252186c30982dd037609920a5c24f037e1eba010c021058d03560ea83a501a900862d0814b043a0abc06f8021036a1ebc3c682a7106a0e241b681a503d60ca416c881483d707ac19d8807048b0cbc4e4414b854e052c3f287af070e01e4276824f048a20d405f813f06522054028834b096a01ec32d830082971f940a587e5037e014440a8329071206dc31285c3053106fe2c38ab30166052a0dbc067100e0b0c1808141106904861bf806706260c8c05284df024206020a5c1bf0f1904e609c82c682470cc41da8122827306dc06f87af05de052c3e8816d0a660bcc15088150f1a0ca441a8443097a04e440383410d3228b408a8a328273110c202883108ca04e20a5c2ef02950cc64e783b314590ca61968814864b01c400f414b86760bcc299814b08860c92177c1a505dd0c96197845b146506de0db87e48487110c12141b786520a540db87d104360c943d7824580f2091441a4329849e1f9419287ae82971e3440386990296016a192c2930fa10b4e3dc82930fa906fe0d281be853312f40f0c0c900f504e62528329058614ac1b581c703c2181c30585af0bba0b4c09c82dc83c3071c252852b05420dac11a834d0a2a14242d785d10532078409cc46b082904ce0998139003d0bbe18c87d0848b02fc25a840508860912149c443097a0bba146c387051a0d8205cc12b065e132a045c08b052602e218cc4a90a5602e404585ed0ba20c62191c16f06fe07b217bc5b910350b8e17184c485d311340b242e385c619d2166c3790c2d0ad653d806d059a016a0dcc39d0b0e148419c81b8847b02fc1334237847a08da14cc3690532071c17b834b05b9035606a82b505d10c6e2da882e853b0a740e389ec862f16d43e9431386fe029415786b70a5a0dfc10e80a504990c2e06780d3003d0bfe2da878e80630e2c0ed803085df0a2c10d8391080a14f434a42e18b6a1fa215cc2b9069108e605c808b04710b56227827c859b145c12d427d835609f2163c2691511072e1ba81ca851306ac14442ab89460b3208fc4b109890406080811e8553094c126852c83e3011c0f7c1ef12b607c450e41ef840e07ba13ec4b30636059a126c25309fa0932137c5b90ebd09a62dc85b510490976251849f0efd07b62d0821d05fd04d61bf801f010e04d40c441e9896209fa0eec52500fe0f6a043c09b010d06162da87b2823f09a41b2410d8b6a1d9a043c0ab003d003e22f80c3010e25bc007898281af14f4188407b8a7a09fa01ac76304fa00d203ac3a5043a0dfc057804b02c2035c05b81e9148d012e0a38131030900d641a81c1106a1d8c22c80350f9e01d43c584a30362013c0f680bf009501d600e826e809701e43d6403b86ee012a01ac26f06ee17fc41a8763007628fc3c584a308b21f8c01a87ad0966059c5218675059900d641a803b04de16d401a8836807720d43b1882b04de01ec3d681ab021a1f8c0cc8805023e1e2c04380750075047e41a876300f61eb40d5882b04de043412e87e2821b12cc0d584590b6a043441b801d0f1501ee137837700f60ab408f407b8ec620ac13788350fc601ec3c581b1010e16d441b84c1049e01e4409875d03b607744b4407b86ee01ec0e0426f83e620d2007c00f154902be1bf80ae84bb0ab43b18a3f08b2) (ReplayFast.packedGroup 6 0xd4433f80fd014628fc05687c30fbe0e44064828b007604e430a880d0bee161c012813f004101de00e85b905ee207403b80a3015a12bc08580b3090e0c143ef880d019201ec0f0407789da131c05e8079027e15e429b80bf00ed042e3ef82930f8502b62dc80ac82131ea4226802f895e20641f2810908f611e423a86670cd6170c2f2843b005e05e2084c4af02ca13141c68675101a298c3318a7b08ea14dc241843a815b035408582cd05ae04243d4810f015a0f1418787f302620c2c0e783e90f8620640e383e5131e27040c681591359043e06a810b059a0b5c226853305ee116c1f487c3103214ac116410b859a09a2084c0df059a0b1a081c2b314ca0d6c0da40f580f603b206bc1a701ad013624f804c81db12d40c0408b86e6022a075c4bd041d02ae05080aa81a30ddc06840b98172009a047c08f0356069c3a640e791a21a32072c58714f606e418f814f0bf902de0e387a080ab080c3ef400981fa01540568009028e083405b4009874a05840ce81310096124400440db85e205fa06bc1630205034e41081411019033e09b837d02de0b141cf80d705d502d61ae806c815315cc06d401f8b420e9c131837b055e02a400f81f703d9007e1bd821d055e02a404c80ab04a6093405a801e8133088c06784070132020205ac0d3016900de01b82aa81b715d40c340d786120392055c2af043a0dec31f40a586e608e2051c5b90f51027e0f985b5039620da032c5b500ca1f4a04ec31b078a0bfa006c6770bbe19d4521837302fa05ec041800c813716d44194095813a13aa047c75703621db2039c073064901fe0d3878280e30f1406d405f82820592026c45709890036094833d06ea064c0ca813f017e05a4052807100e60d7c31e800c80871f5c02181cb05c1010e2dc87de804f16e401387d705da1f7a01bc65d1195009e2dc8037009a009c3f9801789da051c26080790b4205c400b8a8f151a0774256818e80770a2c06b402b80fa00aa013c04d09820ea401d819109da051c0518079019a02dc039803700860d0c1288a8d01da18c4093807d004e164402f407781d608ec0f44043806e016201dc043006e00ec02cc5b90fe5010e01b875b006e01640218079017e0a5c2278779063a1eea027c4a30362013a02cc5b905721fca026c037009316d440440438f760b2c2da877a806f01dc026826100b213b403c80cd016e01cc0e48147075213040c88093008604cc2d08171068200dc0d18287009215cc0de802880b313b403c80cd016e01cc02c80570682075c15b80e8809b01dc130807f0b7201dc1a0804d04de067c1bd87830362113c06280410cf216c405e812f0442148c15e82530522152a03fc07704c201dc2dc84c10752097c03f875e809f1164027407f8f060b2c3e1407785da09a2003c381000d00de01b81710b42130403c84ed028e02f4256846f03ba063a02cc3a1058a0ccc0a64037949e1a6404f8095006d0156276814700f213042d0817109560b9c03f849b062a136426f85810225013609b869901ea02ac04d8487016e066c02a8168808f010432c82f880730f1401c86988083113c08f403f849e0b1a003c1710b420ea405e84c700f2001c2764025872218ba00cc3790399004e1c4808e8003201c00982b1009a000433f82b305061f943e88019017e043c084878d10720e4c0234019802601041cd8a470926121c09682b300020ac4026827701c6009408a864f0a8e06ec41a81c70031009600980410736291c2498487025a0ac402682b3000219fc3f2878d107205ac0e3803f004a054440a404d8002010403e801305660ac405e812700b2009c03c82db0006045a023c7d106e2086c06b860f0c0a071c02385610469010603b80bf00260ac4159828300821ee43ea879f0a7a0e4425e804d0c2a178c40181810ff9010603b81090216043c05f8001002619fc159828301ce1e340208793097a14f43e683430f8e11240c0804703de19840ec85c704cd01061b8821b0f5e071c1c8804d008e183c2b08040808f011c32a82a480ef004c15880010cfe0acc1418077100e09dc07182170f1a0dc43f282490fa21ebc41c803f0436071c064859f057e205427889950af20e5c19c82c10b9e0c7a03bc01305620acc14187e50a7a0e7409e8793023612f43e383910f9a0d0c0c083bd0cc20d4c2f285c7032e01dc133813f060e1ef209ec7af0a7a0e4406484bd0406013434e86150bc6060441a4127958e133452d40e780260ac43f240c78746161c19d8091829209aa034c2c303b603fc0a082fa8027004c411404d8192035a010c33b06420d4c0224013900e0b1c1418013004213b405e84c7049e04fc29b85790fa2205415785e70fca01443128613047a01e2010c013065e0da400082830fa21ebc15783890fca091c0d28a3f0f19004e1638229056e037c1638229056e00040108013060a29ec243849304e209b4139804c80271ebc1c482c704520adc41a83a7038e0cbc1b48001050620541618013028206943c680ad061e0114094813106aa0b7430c8a430ade01dc18080bf03b20a041a28543003e0fa4038815900d101362c3833b0386077c07380a3085a18f41ec801e80430b1c11482b7038e19543d780210b0e29ec52d833b038900861c482c7106a0e9c197836900020a0c40a82c3002605040d2878d061e0114094835505ba))) (q (q (ReplayFast.packedGroup 6 0x5c134400f889a16e4001801d0356006c00c80170176003c01580cf004200d2015c00904fa010a007c019002e0bdc00e81ab0316000c007807a803b005c001826e803316e4001801b0316006400b826f001200741be8a3f095604dc056818901060a2402180cf006a036c010c03b00fd0076001818b002e09bc004825d006a09f402a80428037005c00480588033005c0018070802f005c00d801905da061200cc0170032006c001810d01b600240cc82d500850066001801b021a06ac18b801d013612cc1cc879d05fe01bc2ef867700310076001801700360434004809f0086035c079809c8037072c00bc01d06ee005c00480490f4203bc01340178012012400e837701f20024024801d0036010c14780c1000600d40b385f50c2617cc311801705be00aa00ec01d004100ae00487ec803b006c0018009009200d400e8779002b113c00a402180121eea00dc00900061d6a00bc14101b1002600482690012000c0868343002e1e740fc809b0732061417084b30356059c52186750033013432740178012000c08682ff0362128c00b8647062e232c2ef86770081005e00482ff000604341a182e1002e2abc1bb82cb062d005e00481850966000c08681b105c206a42f885df0256026a00ac4af006d002600b85a105a2000c1378015098606ac0d880a300f6130426380bd0752093c03c80090042092c17b8533015a14ac14d8463145d005600b82d10b42006c00c84c1098e0ea4127802100f6000c01a84af04de16e422c84a3002900860b8837f032202bc02581008033000c00d8035002e09bc05180210b72116400c802b01a600ba00cc0170b72000c1378459014600d403d825d00322072015c37f02de08741d38a7b060a161c19d80c704f2077c243849301ba021c09a824d04e60202010c0170b721f7c001826f014600d40b385f50b86030429e80ed1031006e001801704de0b44056801b08b20a8c01580170b72006c127880d0586000c13780ad054602f429b836f05761f7c1c5821b00f222b4010402b800e002410a8204804322a40db401b802e000c13780a3096616e422c802b00fe0e34010803502f2034c2fa80c30b86006c2bc82190a6e10f423d828480430084051402b8b72000c13780a314f600d429b80c3033e011c40c4017802e000c1a18233047d005e00e801680370e340a0801b0509005e001808f002e000c1bb861f055a00d4015804f00620e7415680890686000c01a802b00ba1e6c3d2832b03b61e6c07080c51335017622c84a30032204403087e0809f000c01a8a7b0a6e116402787730eda03ac23d827c809f29ec29b84a3009e1e6c06280470f55013e251801904fa1f82018c0950ee5005e0018035095e00ac22c8031009e11640bf801700761df2018c459095e00c4027c76d006e1e52018c17f14f614dc00b80c3008e1e1200bc4590032005c3e5402b800600ac00e808e8057007400181830ec61d5c3a6844d0ec20066257822b01f5005e061804e801b00140e74003800600340e04003802e00641ce800d0c620d0c3ba82b1077a1f8c1a98367010a02240018813020a2012001c01905620e74044800d05660a0c33f84c3006201f4001802b03e1005e00c839d001a007431883430eea0a0c15982b1077a0d4c1b3808501121e2c00b80310fc620ac3e7821b014a096410d81c7011500c63c581a70f4201743cb401983e60036006817504d200340ba80190062003406f80558b72097425780a30fe601dc22684c50cea290c0bc8587011a04fc084403b871a017a018c00d02ea16e400680df0062128c25780a3034e113400ac015103900c60068175003201ea006c03b003216d4034800d01a2148419b835302420b843d987d300aa080a006c069007602dc02180270c620acc2da8019095e0bfc3d98809102e1f4c02a84a300ca0e4407f831b0bea003430984c50ab200c205bc03b00d216d400c80b705c21ecc40b805500c102de1a185b50276038c17088170a7a076c1958a2280d300ec03485d70a420d4c042c337073a0392034c03b073a1dd400c8631056601a402180270f421de43dd81a7040501a601d839d0112006403480b70ee61f6c3cd81a7010a1f8205bc39d06860ef41b3863105660a0c3ba801900ba02dc3df82030f4902de1a18104812b1db4030877c80bb01740b581a70f4a1e540ed832b05860e2c05b821b11b61a342a781f480bb1db43be876f03b60cac02e4069807618c4159839d068602243ba84c7017a01f4001812f0992133c0e8811680ab0bfc0d38184807716e402a803f014600ec00c807b094612bc04a87de80ab0154051807f0282006403d84a3071a00ec1744061865601a202ac03b058e01e4276813f017e0b1c05e8537098e15e400c807b09461134030403b8076006403d82c7095e130c0d381b30146093c05c84c7017a01e427685790a6e02fc09f8055101a1f7c161838b06560c0a01dc019058e00ec0518077004316e401040ad8b721f0a03fc5b9101901ee2dc878280ef06b403f4069872201a2030c4af05c5015631286270b86199414f403b8076009a022c64b07d6018408c403b85a2001a010c0550f850066056802104d20b8433f83790f3a148408183430c620c6c1ac8383073614cc0358283030a00640b685b51012205c3e9836f038e0b0c10d852b01cd00862dc8077008a) (ReplayFast.packedGroup 5 0x26400b803b14f6161c036805b016a0b6c02e401780060024013800700a600d401c801d028203fc2f985c1002e006a012c01f0006003c1e285330096010422d8242803f007c00480270002000c0078025076623bc0038053006a005403780a7003601140a94015800e007425c816d01aa02cc51f80430072127402080c90a7a0052012c01f0012009c017800100060914007401f8012009c001800f009e0a8401580d50021000e004802700be072c00140198406010a001c6310012009c141802100020164158802b06ea0cfc290877506b201ac00c8009004e001c026800304360124018803b008e007401f8033097a0dcc0648615003e13c42fb82fd004900b6031827503c60864342401f872606fc2d5400b815616841d3826306160874010827b003e0dec02b800b00c600b401e815d0a820c4c0cc800f054e0182005c00b00a101be0258533024501a62ad89b880cb00ac299804b05390176083809100e6046201ec39f0cad00de0138007003900c62cf80188043000403382af05660a0c16382b5000e006c0308021006e00f4018853d00b9018601a803b065a015202bc21f012e020420482a880530a9c007400780520bb4003402980be001e16384c1075213b40658191028e00a400080570c62001a02bc0fd01e20472014c4ed02b213041d4815f0196037c1278057039602f40eb846f024a03a403c80cd0222037c26085a102e2075415b81af06f6072411b82550052068202fc0010c61017606480f480b3002402182b1004d015601f836d070a014c16c801c80a30dec1b280b105ca02840284053803a003c0d2803e80a30d4c0a24003800609da027c00303a500060018000809b000c10b404b80060bca024c0030491011e00180508087000c3f24041800620b201fc0030f1900f6001880a8077000c40a4039800620c201bc003103d00d600188348063000c3d3402f8006201a015c0030fa1009e00187648043000c3ee401d80061eba00dc003104d00660018838802f12d423282ce802b1194202848504fd004e00180111045001e00380df058d001e00180110fba00fc405878100020b1c1d484ed00f2130402b8191028e05cc0038093017a04bc2918053007a074c0ed89c312ea05dc4d24011800600443c687af0006201c15380131061004600182c701be093c2768079027e02fc40388350fca205429e84c70af2179c31285c301da209a007c003104500260088003802e09a42dc8015001e005c004800300b21ea401380a9068201d401c8078802b00542d0800f002e002402c87a9015a009c05483a504c60d0414380f6802b007400b800300f6005401a400f801e)) (q (ReplayFast.packedGroup 3 0x26ca00ac009006d0046013802f0baa00ac03281c7061e055c4d4400d8016166c0058341006a006400580030012009c000803b002e001c00d8011003a0504006855f11f226cc00a8157061e012a006c019007600240138007002e006c00e8141005e002c00180110002007c01581c7001a0c3c0ab85e113510036017853300ca00344da401f800200540da80d5004623f412086690401006e001800e80330cec0054017800600a2005c009004e000c1638007001e007c00b800b00ce013c15a8060802f005c004802b004e001c00e80030032009402940178012009c00182c70056007c00383a7004a00fc02983190082) (ReplayFast.packedGroup 2 0x3001e0054004802700060b1c0068a7b007600d40a0801300160c9c003802b054201541a080010022005c0ad802d000a073c10040138012009c0108003058e00340058341002602cc0da848706b60f7200bc0170ace01a200bc9b70aa6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16865 : (runProg 6 (evenMask 217) (s16865,get4 s16865 0) p16865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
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
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h20 h39 h56 h62 h64 h76 h80 h84 h100 h103 h108 h120 h124 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16865 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5623 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1000 20),Z7534,(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1837,Z3510⟩,⟨⟨Z244,Z6130,Z244,Z244⟩,Z1200,(R u45 Z2304 45),Z3830⟩,⟨⟨Z377,Z6482,Z377,Z377⟩,Z1381,(R u113 Z2557 113),Z4326⟩,⟨⟨(R Z718 u80 80),(R Z7071 u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1552 u126 126),(R u124 Z3026 124),(R Z5143 u112 112)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5741 u62 62) u107 107) u126 126),Z35,Z35⟩,⟨(R u93 Z1077 93),Z7583,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1967,Z3574⟩,⟨⟨Z285,Z6270,Z285,Z285⟩,(R u56 Z1216 56),(R u45 Z2331 45),Z3883⟩,⟨⟨(R u65 Z440 65),Z6606,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1409,Z2681,(R Z4528 u106 106)⟩,⟨⟨Z776,Z7206,Z776,Z776⟩,(R u93 Z1591 93),(R u109 (R u93 Z3147 93) 109),(R (R Z5245 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5966,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,Z2030,Z3637⟩,⟨⟨Z308,Z6350,Z308,Z308⟩,Z1254,(R u109 Z2424 109),Z4124⟩,⟨⟨Z531,Z6793,Z531,Z531⟩,(R u124 (R u76 Z1455 76) 124),Z2828,(R (R Z4732 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7402 u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1657 u80 80) u128 128),Z3333,(R Z5459 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6054,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1167,(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),Z3688⟩,⟨⟨(R Z350 u103 103),Z6418,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1335,(R u113 Z2516 113),Z4202⟩,⟨⟨(R u76 Z605 76),Z6869,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u93 Z1494 93),(R u64 (R u56 Z2854 56) 64),(R (R (R Z4887 u62 62) u106 106) u126 126)⟩,⟨⟨Z980,Z7495,Z980,Z980⟩,(R (R Z1762 u100 100) u106 106),Z3417,(R (R (R Z5570 u62 62) u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5652 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1004 20),Z7541,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u109 Z1917 109),Z3531⟩,⟨⟨Z263,Z6156,Z263,Z263⟩,Z1204,(R u109 Z2314 109),Z3850⟩,⟨⟨Z382,Z6502,Z382,Z382⟩,Z1386,(R u49 Z2591 49),Z4370⟩,⟨⟨Z722,Z7083,Z722,Z722⟩,(R u29 Z1556 29),(R u124 Z3034 124),(R (R (R Z5176 u62 62) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5788 u62 62) u100 100) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z7634,Z1095,Z1095⟩,Z1973,Z3589⟩,⟨⟨Z289,(R Z6301 u80 80),Z289,Z289⟩,(R u56 (R u20 Z1220 20) 56),(R u45 Z2338 45),Z3982⟩,⟨⟨Z459,Z6654,Z459,Z459⟩,Z1414,Z2734,(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z785,Z7308,Z785,Z785⟩,(R u93 Z1595 93),(R u64 Z3216 64),(R (R Z5266 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5982,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1137,(R u56 (R u39 Z2036 39) 56),Z3644⟩,⟨⟨(R u39 Z320 39),Z6366,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u93 Z1287 93),(R u49 Z2498 49),Z4140⟩,⟨⟨(R u76 Z541 76),Z6800,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u29 Z1474 29),(R (R Z2836 u103 103) u120 120),Z4755⟩,⟨⟨Z926,(R Z7423 u80 80),Z926,Z926⟩,(R u113 (R u65 Z1695 65) 113),Z3351,(R (R Z5479 u62 62) u126 126)⟩⟩,⟨⟨⟨Z139,Z6070,Z139,Z139⟩,Z1172,Z2154,Z3722⟩,⟨⟨Z354,Z6438,Z354,Z354⟩,Z1355,(R u113 Z2521 113),(R Z4216 u100 100)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z6933 u80 80),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R u29 Z1501 29),(R u56 Z2859 56),Z5062⟩,⟨⟨(R Z986 u84 84),Z7504,(R Z986 u84 84),(R Z986 u84 84)⟩,(R (R (R Z1812 u100 100) u103 103) u107 107),Z3451,(R (R Z5586 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1008 20),Z7552,(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z1940,Z3539⟩,⟨⟨Z270,Z6198,Z270,Z270⟩,(R u56 (R u20 Z1208 20) 56),(R u109 Z2318 109),Z3857⟩,⟨⟨Z391,Z6526,Z391,Z391⟩,Z1393,(R u113 Z2605 113),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨Z745,Z7087,Z745,Z745⟩,(R u29 Z1567 29),(R u124 (R u108 Z3086 108) 124),Z5208⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5845 u62 62) u106 106) u112 112) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z7699,Z1114,Z1114⟩,(R u39 Z1978 39),Z3596⟩,⟨⟨Z293,(R Z6310 u80 80),Z293,Z293⟩,Z1235,(R u45 (R u39 Z2384 39) 45),Z3996⟩,⟨⟨(R u76 Z486 76),Z6674,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1440,(R Z2783 u120 120),(R (R (R Z4584 u62 62) u100 100) u126 126)⟩,⟨⟨Z792,Z7335,Z792,Z792⟩,(R u64 Z1624 64),(R Z3261 u128 128),(R Z5306 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5998,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1144,(R u56 (R u39 Z2040 39) 56),Z3656⟩,⟨⟨Z331,Z6383,Z331,Z331⟩,Z1307,(R u113 Z2508 113),(R Z4164 u106 106)⟩,⟨⟨Z550,Z6810,Z550,Z550⟩,(R u93 Z1484 93),(R u56 Z2844 56),Z4772⟩,⟨⟨(R Z931 u84 84),(R Z7439 u80 80),(R Z931 u84 84),(R Z931 u84 84)⟩,Z1712,Z3373,(R (R (R Z5501 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z6110 u80 80),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1181,Z2209,Z3741⟩,⟨⟨Z361,Z6454,Z361,Z361⟩,Z1360,(R u49 Z2530 49),(R Z4234 u112 112)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6950,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u29 Z1506 29),(R Z2970 u60 60),(R Z5108 u106 106)⟩,⟨⟨(R u20 Z992 20),Z7513,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1819,Z3462,(R Z5603 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,Z7572,Z1042,Z1042⟩,Z1956,Z3563⟩,⟨⟨Z277,Z6238,Z277,Z277⟩,(R u20 Z1212 20),(R u109 Z2326 109),Z3875⟩,⟨⟨(R Z400 u80 80),Z6550,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1402,(R u113 Z2616 113),(R (R Z4506 u62 62) u126 126)⟩,⟨⟨(R Z771 u80 80),Z7095,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u93 Z1581 93),(R u124 Z3093 124),(R Z5230 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5868 u62 62) u112 112) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,Z7833,Z1119,Z1119⟩,(R u39 Z1996 39),Z3617⟩,⟨⟨Z297,(R Z6330 u80 80),Z297,Z297⟩,(R (R Z1250 u84 84) u120 120),(R u45 Z2395 45),(R Z4028 u107 107)⟩,⟨⟨(R u76 Z499 76),(R Z6780 u80 80),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u124 Z1446 124),(R u56 (R u39 Z2795 39) 56),(R (R (R Z4688 u62 62) u107 107) u126 126)⟩,⟨⟨(R Z799 u12 12),Z7384,(R Z799 u12 12),(R Z799 u12 12)⟩,Z1643,(R u64 (R u56 Z3284 56) 64),(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6030,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1148,(R u56 Z2050 56),Z3680⟩,⟨⟨Z343,Z6406,Z343,Z343⟩,Z1322,(R u113 Z2512 113),(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z6823,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u93 Z1489 93),(R u64 (R u56 Z2848 56) 64),Z4799⟩,⟨⟨Z936,Z7489,Z936,Z936⟩,Z1757,Z3392,(R Z5527 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6115,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1193,(R u45 Z2298 45),Z3761⟩,⟨⟨Z366,Z6471,Z366,Z366⟩,Z1370,(R u113 Z2553 113),Z4252⟩,⟨⟨Z692,Z7039,Z692,Z692⟩,(R u93 Z1529 93),Z2999,(R (R Z5125 u62 62) u126 126)⟩,⟨⟨(R u20 Z996 20),Z7522,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1828,Z3467,(R (R Z5610 u100 100) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5638 u107 107) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1001 20),Z7535,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R Z1843 u44 44),Z3527⟩,⟨⟨Z247,Z6146,Z247,Z247⟩,Z1201,(R u45 Z2306 45),Z3842⟩,⟨⟨Z378,Z6486,Z378,Z378⟩,Z1383,(R u113 Z2558 113),Z4334⟩,⟨⟨(R Z719 u80 80),(R Z7074 u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1553,(R u124 Z3029 124),(R (R Z5146 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5745 u62 62) u112 112) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z7584,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1969,Z3575⟩,⟨⟨Z286,Z6274,Z286,Z286⟩,(R u56 Z1217 56),(R u45 Z2333 45),Z3884⟩,⟨⟨(R u65 Z446 65),Z6610,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1410,(R u113 Z2708 113),(R Z4532 u107 107)⟩,⟨⟨Z779,Z7207,Z779,Z779⟩,(R u93 Z1592 93),(R u109 (R u93 Z3150 93) 109),(R Z5253 u112 112)⟩⟩,⟨⟨⟨Z87,(R Z5970 u80 80),Z87,Z87⟩,Z1133,(R u56 (R u39 Z2033 39) 56),Z3639⟩,⟨⟨(R u39 Z309 39),Z6354,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u29 Z1255 29),(R u64 Z2455 64),Z4132⟩,⟨⟨(R Z534 u12 12),Z6794,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u124 (R u76 Z1458 76) 124),Z2831,Z4751⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7411 u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z1658 u80 80) u128 128),Z3335,(R (R Z5462 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6058,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1169,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3716⟩,⟨⟨(R Z351 u103 103),Z6426,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1347,(R u113 Z2517 113),Z4204⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z6874,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u93 Z1496 93),(R u64 (R u56 Z2855 56) 64),(R (R (R Z4892 u62 62) u107 107) u126 126)⟩,⟨⟨(R Z983 u84 84),Z7496,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1765,Z3422,(R (R (R Z5575 u62 62) u107 107) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5658 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1005 20),Z7542,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R Z1920 u103 103),Z3533⟩,⟨⟨Z267,(R Z6174 u80 80),Z267,Z267⟩,(R u56 Z1205 56),(R u109 Z2315 109),Z3854⟩,⟨⟨Z385,Z6510,Z385,Z385⟩,Z1388,(R u113 Z2602 113),Z4376⟩,⟨⟨Z724,Z7084,Z724,Z724⟩,(R u29 Z1564 29),Z3038,(R (R (R Z5181 u62 62) u107 107) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5805 u62 62) u107 107) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z7637,Z1107,Z1107⟩,Z1974,Z3593⟩,⟨⟨Z290,(R Z6302 u80 80),Z290,Z290⟩,(R u56 Z1221 56),(R u109 Z2364 109),Z3984⟩,⟨⟨Z478,Z6658,Z478,Z478⟩,(R u20 Z1415 20),(R u56 Z2750 56),(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z786,Z7310,Z786,Z786⟩,Z1606,Z3237,(R (R (R Z5275 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5986,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1140,(R u39 Z2037 39),Z3647⟩,⟨⟨Z321,Z6368,Z321,Z321⟩,(R u93 Z1292 93),(R u49 Z2505 49),Z4148⟩,⟨⟨(R u76 Z543 76),Z6801,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u29 Z1477 29),(R (R Z2837 u103 103) u120 120),Z4757⟩,⟨⟨Z927,(R Z7426 u80 80),Z927,Z927⟩,(R u113 (R u65 Z1701 65) 113),Z3352,(R (R (R Z5492 u62 62) u106 106) u126 126)⟩⟩,⟨⟨⟨Z141,Z6078,Z141,Z141⟩,Z1173,Z2156,Z3724⟩,⟨⟨Z355,Z6442,Z355,Z355⟩,Z1356,(R u49 Z2523 49),Z4220⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6934 u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u29 Z1502 29),(R u49 Z2895 49),(R Z5068 u112 112)⟩,⟨⟨Z988,Z7506,Z988,Z988⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),Z3452,(R Z5593 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5696 u62 62) u107 107) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1009 20),Z7553,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1943,Z3540⟩,⟨⟨Z273,Z6202,Z273,Z273⟩,Z1209,(R u109 Z2319 109),Z3861⟩,⟨⟨Z392,Z6534,Z392,Z392⟩,Z1394,(R u113 Z2612 113),(R Z4432 u100 100)⟩,⟨⟨Z747,Z7089,Z747,Z747⟩,(R u29 Z1568 29),(R u124 Z3087 124),(R Z5217 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5852 u62 62) u106 106) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1116,Z7707,Z1116,Z1116⟩,(R u39 Z1983 39),Z3613⟩,⟨⟨Z294,(R Z6314 u80 80),Z294,Z294⟩,Z1241,(R u45 Z2386 45),Z4008⟩,⟨⟨(R u76 Z488 76),Z6678,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u76 Z1442 76),(R (R Z2784 u120 120) u126 126),(R (R Z4614 u62 62) u126 126)⟩,⟨⟨Z793,Z7337,Z793,Z793⟩,(R u64 Z1625 64),Z3263,(R (R Z5312 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6006,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1145,Z2045,Z3672⟩,⟨⟨Z332,Z6386,Z332,Z332⟩,Z1309,(R u113 Z2509 113),(R Z4168 u107 107)⟩,⟨⟨Z555,Z6812,Z555,Z555⟩,(R u93 Z1485 93),(R u64 (R u56 Z2845 56) 64),Z4773⟩,⟨⟨(R Z932 u84 84),(R Z7444 u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1723,Z3375,(R (R Z5508 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z6112 u80 80),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1184,(R Z2210 u44 44),Z3756⟩,⟨⟨Z362,Z6458,Z362,Z362⟩,Z1362,(R u113 Z2549 113),(R Z4236 u112 112)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6951,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u29 Z1508 29),(R u124 Z2976 124),(R (R Z5113 u62 62) u126 126)⟩,⟨⟨(R u20 Z993 20),Z7514,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1821,Z3463,(R (R Z5606 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5723 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1044 29),Z7579,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1962,Z3564⟩,⟨⟨Z281,Z6242,Z281,Z281⟩,(R u20 Z1213 20),(R u109 Z2328 109),Z3880⟩,⟨⟨(R Z401 u80 80),Z6554,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1406,(R u113 Z2617 113),(R (R Z4508 u62 62) u126 126)⟩,⟨⟨(R Z772 u80 80),Z7096,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u93 Z1582 93),(R u124 (R u108 Z3098 108) 124),(R (R Z5233 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1121,(R u39 Z1998 39),Z3620⟩,⟨⟨Z298,(R Z6334 u80 80),Z298,Z298⟩,(R Z1251 u120 120),(R u45 (R u39 Z2396 39) 45),(R (R Z4042 u62 62) u126 126)⟩,⟨⟨Z502,(R Z6781 u80 80),Z502,Z502⟩,(R u124 (R u76 Z1449 76) 124),(R u56 Z2796 56),(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7398 u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1653 u80 80),Z3317,(R (R Z5441 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6042 u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1154,(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),Z3683⟩,⟨⟨Z347,Z6407,Z347,Z347⟩,Z1323,(R u113 Z2513 113),(R (R Z4184 u62 62) u126 126)⟩,⟨⟨(R u76 Z599 76),Z6831,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u93 Z1490 93),(R u64 (R u56 Z2849 56) 64),(R (R Z4836 u62 62) u126 126)⟩,⟨⟨(R u20 Z941 20),Z7490,(R u20 Z941 20),(R u20 Z941 20)⟩,(R (R Z1759 u100 100) u106 106),Z3393,(R (R Z5530 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6118,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1195,(R u45 Z2299 45),Z3763⟩,⟨⟨Z367,Z6474,Z367,Z367⟩,Z1374,(R u113 Z2554 113),Z4314⟩,⟨⟨Z694,Z7054,Z694,Z694⟩,(R u93 Z1531 93),Z3018,Z5126⟩,⟨⟨(R u20 Z997 20),Z7523,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1830,Z3471,(R (R Z5611 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5641 u62 62) u107 107) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1002 20),Z7536,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u45 (R u39 Z1873 39) 45),Z3528⟩,⟨⟨Z261,Z6150,Z261,Z261⟩,(R u20 Z1202 20),(R u45 Z2312 45),Z3847⟩,⟨⟨Z379,Z6494,Z379,Z379⟩,Z1384,(R u49 Z2578 49),Z4336⟩,⟨⟨(R Z720 u80 80),(R Z7077 u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u29 Z1554 29),(R u124 Z3030 124),(R (R (R Z5155 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5752 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),Z7618,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1971,Z3577⟩,⟨⟨Z287,(R Z6294 u80 80),Z287,Z287⟩,(R u20 Z1218 20),(R u45 Z2334 45),Z3885⟩,⟨⟨(R u65 Z447 65),Z6614,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1411,(R u113 Z2719 113),(R Z4534 u112 112)⟩,⟨⟨Z780,Z7215,Z780,Z780⟩,(R u93 Z1593 93),(R u109 (R u93 Z3151 93) 109),(R (R Z5256 u62 62) u126 126)⟩⟩,⟨⟨⟨Z88,Z5974,Z88,Z88⟩,Z1134,(R u39 Z2034 39),Z3641⟩,⟨⟨(R u39 Z310 39),Z6358,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u93 Z1281 93),(R Z2457 u44 44),Z4134⟩,⟨⟨(R Z536 u12 12),Z6795,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u29 Z1470 29),(R (R Z2834 u103 103) u120 120),Z4753⟩,⟨⟨Z883,(R Z7412 u80 80),Z883,Z883⟩,(R u49 (R u1 Z1669 1) 49),Z3337,(R Z5464 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6062,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1170,(R u45 Z2084 45),Z3719⟩,⟨⟨(R Z352 u103 103),Z6430,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1348,(R u113 Z2518 113),Z4208⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z6887,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,(R u93 Z1499 93),(R u64 (R u56 Z2857 56) 64),(R (R (R Z4896 u62 62) u112 112) u126 126)⟩,⟨⟨(R Z984 u84 84),Z7501,(R Z984 u84 84),(R Z984 u84 84)⟩,(R u39 Z1770 39),Z3427,(R (R (R Z5579 u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5661 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1006 20),Z7543,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1924,Z3536⟩,⟨⟨Z268,Z6186,Z268,Z268⟩,(R u20 Z1206 20),(R u109 Z2316 109),Z3855⟩,⟨⟨Z386,Z6514,Z386,Z386⟩,Z1390,(R u113 Z2603 113),(R Z4382 u100 100)⟩,⟨⟨Z729,Z7085,Z729,Z729⟩,(R u29 Z1565 29),Z3043,(R (R (R Z5185 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5809 u62 62) u112 112) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z7638,Z1108,Z1108⟩,Z1975,Z3594⟩,⟨⟨Z291,(R Z6303 u80 80),Z291,Z291⟩,Z1229,(R (R (R Z2381 u106 106) u112 112) u126 126),Z3992⟩,⟨⟨(R Z480 u12 12),Z6662,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u20 Z1418 20),(R (R Z2781 u120 120) u126 126),(R Z4556 u100 100)⟩,⟨⟨Z787,Z7311,Z787,Z787⟩,Z1612,(R Z3259 u128 128),(R (R (R Z5301 u62 62) u107 107) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5990,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1142,(R u56 (R u39 Z2038 39) 56),Z3649⟩,⟨⟨Z328,Z6378,Z328,Z328⟩,(R u93 Z1293 93),(R u113 Z2506 113),(R Z4152 u100 100)⟩,⟨⟨(R u76 Z544 76),Z6806,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u29 Z1481 29),(R (R Z2838 u103 103) u120 120),(R (R Z4766 u62 62) u126 126)⟩,⟨⟨Z928,(R Z7428 u80 80),Z928,Z928⟩,(R u113 (R u65 Z1704 65) 113),Z3359,(R (R Z5494 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6082,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1178,Z2204,Z3737⟩,⟨⟨Z356,Z6450,Z356,Z356⟩,Z1357,(R u49 Z2525 49),(R Z4228 u106 106)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6935 u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u29 Z1503 29),(R u113 Z2934 113),(R (R Z5071 u62 62) u126 126)⟩,⟨⟨(R u20 Z990 20),Z7507,(R u20 Z990 20),(R u20 Z990 20)⟩,(R (R Z1814 u100 100) u103 103),Z3455,(R (R Z5596 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5700 u62 62) u112 112) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1012 20),Z7557,(R u20 Z1012 20),(R u20 Z1012 20)⟩,Z1945,Z3542⟩,⟨⟨Z275,Z6210,Z275,Z275⟩,(R u56 Z1210 56),(R u109 Z2321 109),Z3866⟩,⟨⟨Z395,Z6538,Z395,Z395⟩,Z1395,(R u113 Z2613 113),Z4434⟩,⟨⟨Z748,Z7091,Z748,Z748⟩,(R u29 Z1569 29),(R u124 (R u108 Z3088 108) 124),(R (R Z5220 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5855 u62 62) u107 107) u112 112) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1117,Z7718,Z1117,Z1117⟩,(R u39 Z1984 39),Z3614⟩,⟨⟨Z295,(R Z6318 u80 80),Z295,Z295⟩,(R Z1248 u84 84),(R u45 (R u39 Z2393 39) 45),(R Z4010 u100 100)⟩,⟨⟨(R u76 Z496 76),Z6682,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u124 Z1443 124),(R (R Z2786 u120 120) u126 126),(R (R Z4616 u62 62) u126 126)⟩,⟨⟨Z797,Z7338,Z797,Z797⟩,(R u64 Z1626 64),(R u64 (R u56 Z3272 56) 64),(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6010,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1146,(R u56 Z2046 56),Z3675⟩,⟨⟨Z334,Z6394,Z334,Z334⟩,Z1310,(R u113 Z2510 113),(R Z4170 u112 112)⟩,⟨⟨(R Z564 u107 107),Z6813,(R Z564 u107 107),(R Z564 u107 107)⟩,(R u93 Z1486 93),(R u56 Z2846 56),(R Z4774 u100 100)⟩,⟨⟨(R Z933 u84 84),(R Z7453 u80 80),(R Z933 u84 84),(R Z933 u84 84)⟩,Z1735,Z3376,(R Z5516 u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z6113,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1187,(R Z2211 u44 44),Z3758⟩,⟨⟨Z364,Z6462,Z364,Z364⟩,Z1368,(R u113 Z2551 113),(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6959,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1527 93),(R u124 Z2987 124),(R Z5117 u100 100)⟩,⟨⟨(R u20 Z994 20),Z7516,(R u20 Z994 20),(R u20 Z994 20)⟩,Z1822,Z3464,Z5607⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z7580,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1963,Z3566⟩,⟨⟨Z282,Z6246,Z282,Z282⟩,(R u56 (R u20 Z1214 20) 56),Z2329,Z3881⟩,⟨⟨(R Z405 u80 80),Z6578,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1407,(R u56 (R u20 Z2647 20) 56),(R Z4516 u100 100)⟩,⟨⟨(R Z773 u80 80),Z7110,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u93 Z1583 93),(R (R u124 Z3100 124) u128 128),(R Z5237 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5958,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1122,(R u39 Z2001 39),Z3633⟩,⟨⟨Z299,(R Z6338 u80 80),Z299,Z299⟩,(R (R Z1252 u84 84) u120 120),(R u45 (R u39 Z2397 39) 45),Z4048⟩,⟨⟨(R Z510 u106 106),(R Z6782 u80 80),(R Z510 u106 106),(R Z510 u106 106)⟩,(R u76 Z1451 76),(R u56 (R u39 Z2797 39) 56),(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7399 u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1655 u80 80) u128 128),Z3319,(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6046,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1155,(R (R (R Z2079 u100 100) u103 103) u120 120),Z3684⟩,⟨⟨(R Z348 u103 103),Z6410,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1328,(R u113 Z2514 113),Z4194⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z6833,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u93 Z1491 93),(R u56 Z2850 56),(R Z4839 u100 100)⟩,⟨⟨Z962,Z7492,Z962,Z962⟩,(R (R Z1760 u100 100) u106 106),Z3395,(R Z5537 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6122,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1196,(R u45 Z2300 45),Z3771⟩,⟨⟨Z368,Z6475,Z368,Z368⟩,Z1376,(R u113 Z2555 113),Z4316⟩,⟨⟨Z695,(R Z7068 u80 80),Z695,Z695⟩,(R u93 Z1532 93),(R Z3021 u60 60),(R (R Z5136 u62 62) u126 126)⟩,⟨⟨(R u20 Z998 20),Z7531,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1831,Z3472,(R (R Z5612 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5645 u62 62) u112 112) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1003 20),Z7540,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u109 Z1906 109),Z3530⟩,⟨⟨Z262,Z6154,Z262,Z262⟩,Z1203,(R u109 Z2313 109),Z3848⟩,⟨⟨Z380,Z6498,Z380,Z380⟩,Z1385,(R u49 Z2589 49),(R (R Z4362 u62 62) u126 126)⟩,⟨⟨(R Z721 u80 80),Z7082,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u29 Z1555 29),(R u124 Z3032 124),(R Z5158 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5781 u62 62) u100 100) u112 112) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1091,Z7623,Z1091,Z1091⟩,Z1972,Z3578⟩,⟨⟨Z288,(R Z6298 u80 80),Z288,Z288⟩,(R u56 (R u20 Z1219 20) 56),(R u45 Z2336 45),Z3980⟩,⟨⟨Z455,Z6618,Z455,Z455⟩,Z1413,(R u113 Z2720 113),(R Z4536 u112 112)⟩,⟨⟨Z781,Z7259,Z781,Z781⟩,(R u93 Z1594 93),Z3211,(R Z5263 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5978,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1135,(R u39 Z2035 39),Z3642⟩,⟨⟨(R u39 Z315 39),Z6362,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u93 Z1286 93),(R u49 Z2494 49),Z4136⟩,⟨⟨(R u76 Z539 76),Z6798,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u29 Z1473 29),(R Z2835 u120 120),Z4754⟩,⟨⟨(R u20 Z894 20),(R Z7417 u80 80),(R u20 Z894 20),(R u20 Z894 20)⟩,(R u49 (R u1 Z1675 1) 49),Z3339,(R (R Z5468 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6066,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1171,(R (R Z2133 u106 106) u107 107),Z3721⟩,⟨⟨Z353,Z6434,Z353,Z353⟩,Z1354,(R u113 Z2519 113),Z4212⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z6932 u80 80),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,Z1500,(R u64 (R u56 Z2858 56) 64),(R (R Z4903 u62 62) u126 126)⟩,⟨⟨(R Z985 u84 84),Z7503,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1789,Z3430,(R Z5580 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5662,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1007 20),Z7544,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1937,Z3538⟩,⟨⟨Z269,Z6190,Z269,Z269⟩,(R u20 Z1207 20),(R u109 Z2317 109),Z3856⟩,⟨⟨Z389,Z6518,Z389,Z389⟩,Z1391,(R u113 Z2604 113),(R Z4396 u106 106)⟩,⟨⟨Z730,Z7086,Z730,Z730⟩,(R u29 Z1566 29),(R u124 (R u108 Z3081 108) 124),(R (R Z5192 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5816 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,Z7662,Z1111,Z1111⟩,Z1976,Z3595⟩,⟨⟨Z292,(R Z6306 u80 80),Z292,Z292⟩,Z1230,(R u45 Z2383 45),Z3994⟩,⟨⟨(R Z481 u12 12),Z6666,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u20 Z1424 20),(R (R Z2782 u120 120) u126 126),(R (R Z4564 u100 100) u106 106)⟩,⟨⟨Z791,Z7312,Z791,Z791⟩,Z1623,(R Z3260 u128 128),(R (R (R Z5305 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5994,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1143,(R u39 Z2039 39),Z3651⟩,⟨⟨Z329,Z6382,Z329,Z329⟩,Z1304,(R u113 Z2507 113),Z4156⟩,⟨⟨(R u76 Z546 76),Z6807,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u29 Z1483 29),(R u64 (R u56 Z2842 56) 64),Z4770⟩,⟨⟨(R Z930 u84 84),(R Z7429 u80 80),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u113 (R u65 Z1705 65) 113),Z3372,(R (R (R Z5497 u62 62) u107 107) u126 126)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6086,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1180,Z2207,Z3738⟩,⟨⟨Z357,Z6451,Z357,Z357⟩,Z1359,(R u49 Z2528 49),(R Z4232 u107 107)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6938 u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u29 Z1505 29),Z2942,(R (R Z5100 u62 62) u126 126)⟩,⟨⟨(R u20 Z991 20),Z7510,(R u20 Z991 20),(R u20 Z991 20)⟩,(R (R Z1817 u103 103) u107 107),Z3460,(R Z5598 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5707 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1015 20),Z7567,(R u20 Z1015 20),(R u20 Z1015 20)⟩,Z1948,Z3543⟩,⟨⟨Z276,Z6214,Z276,Z276⟩,(R u56 Z1211 56),(R u109 Z2324 109),Z3868⟩,⟨⟨Z398,Z6546,Z398,Z398⟩,Z1396,(R u113 Z2614 113),(R Z4444 u106 106)⟩,⟨⟨Z750,Z7092,Z750,Z750⟩,(R u93 Z1580 93),(R u124 (R u108 Z3092 108) 124),(R Z5229 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5862 u62 62) u107 107) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,Z7771,Z1118,Z1118⟩,(R u39 Z1987 39),Z3615⟩,⟨⟨Z296,(R Z6326 u80 80),Z296,Z296⟩,(R (R Z1249 u84 84) u120 120),(R u45 Z2394 45),(R Z4012 u100 100)⟩,⟨⟨(R u76 Z497 76),(R Z6779 u80 80),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u76 Z1445 76),Z2787,(R (R (R Z4668 u62 62) u106 106) u126 126)⟩,⟨⟨(R Z798 u12 12),Z7339,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1627,(R u64 (R u56 Z3273 56) 64),Z5430⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6014,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1147,Z2048,Z3677⟩,⟨⟨Z340,Z6402,Z340,Z340⟩,Z1321,(R u113 Z2511 113),(R Z4172 u112 112)⟩,⟨⟨(R u76 Z594 76),Z6818,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u93 Z1487 93),(R u56 Z2847 56),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨Z934,(R Z7463 u80 80),Z934,Z934⟩,Z1736,Z3382,(R (R Z5519 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6114,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1190,(R Z2212 u44 44),Z3759⟩,⟨⟨Z365,Z6470,Z365,Z365⟩,Z1369,(R u113 Z2552 113),(R (R Z4248 u62 62) u126 126)⟩,⟨⟨Z682,Z6971,Z682,Z682⟩,(R u93 Z1528 93),(R (R Z2997 u106 106) u126 126),(R Z5122 u112 112)⟩,⟨⟨(R u20 Z995 20),Z7517,(R u20 Z995 20),(R u20 Z995 20)⟩,Z1824,Z3465,(R Z5608 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5738 u107 107) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z7582,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1966,Z3572⟩,⟨⟨Z284,Z6250,Z284,Z284⟩,Z1215,(R u45 Z2330 45),Z3882⟩,⟨⟨(R u1 Z408 1),Z6582,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1408,(R (R (R Z2677 u84 84) u100 100) u120 120),Z4520⟩,⟨⟨(R Z774 u80 80),Z7148,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u93 Z1590 93),(R u45 (R u29 Z3121 29) 45),(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5962,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1124,(R u39 Z2002 39),Z3635⟩,⟨⟨Z300,(R Z6342 u80 80),Z300,Z300⟩,(R (R Z1253 u84 84) u120 120),(R u45 Z2398 45),Z4122⟩,⟨⟨Z512,(R Z6787 u80 80),Z512,Z512⟩,(R u124 Z1452 124),(R u39 Z2807 39),(R (R Z4730 u62 62) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7400 u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1656 u80 80) u128 128),Z3326,(R (R Z5452 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6050,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1158,(R (R (R Z2080 u103 103) u112 112) u120 120),Z3686⟩,⟨⟨(R Z349 u103 103),Z6414,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1329,(R u113 Z2515 113),Z4196⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z6834,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,(R u93 Z1493 93),(R u64 (R u56 Z2851 56) 64),(R (R Z4857 u62 62) u126 126)⟩,⟨⟨Z979,Z7493,Z979,Z979⟩,(R Z1761 u100 100),Z3397,(R (R Z5540 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6126,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1198,(R u45 Z2303 45),Z3823⟩,⟨⟨Z370,Z6478,Z370,Z370⟩,Z1380,(R u113 Z2556 113),Z4318⟩,⟨⟨Z696,(R Z7070 u80 80),Z696,Z696⟩,(R u93 Z1534 93),(R Z3023 u60 60),(R Z5141 u106 106)⟩,⟨⟨(R u20 Z999 20),Z7533,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1834,Z3503,(R Z5620 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16865 ok16865)
