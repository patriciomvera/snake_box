import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s35654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 57349) (lf 57349)) (node (lf 10330428896601853558792) (lf 6346391613663047041048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516157) (lf 1130522262853320712) (lf 516157) (lf 516157)) (node (lf 778323) (lf 1071975468972752984) (lf 778323) (lf 778323))) (node (node (lf 13745036271623) (lf 3318163) (lf 13745036271623) (lf 13745036271623)) (node (lf 95119098552453) (lf 7084333436405832597532) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 972862741193359374) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 91268994875406) (lf 1990887) (lf 1990887))) (node (node (lf 7527046280383705464964) (lf 774708756574732316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15772016811) (lf 7822194198753371848744) (lf 15772016811) (lf 15772016811)) (node (lf 12249124496039062568972) (lf 13153894427) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 114362363281476) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004497941) (lf 6198790635077291409424) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308920467) (lf 7896125293534955274286) (lf 16308920467) (lf 16308920467)) (node (lf 12544308436063486623764) (lf 138003205521456) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2056435))) (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 7969822186296669536392) (lf 7527046284777389129752) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564827) (lf 698140415009931276) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 140754334613612) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9731907717) (lf 3309929) (lf 9731907717) (lf 9731907717)) (node (lf 10846892702916925472774) (lf 7896161312436369653788) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15369609413) (lf 85222083657748) (lf 15369609413) (lf 15369609413)) (node (lf 7315693605) (lf 114359142055956) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 878296496611885096) (lf 96217938911371) (lf 96217938911371)) (node (lf 90673421238059478307602444) (lf 7822284270745919422504) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 16846323828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15973843152) (lf 6789149506826970382372) (lf 15973843152) (lf 15973843152))) (node (node (lf 117108525703317) (lf 85771570872336) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447589) (lf 8265096207105371308084) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1130533261190987832) (lf 1761367) (lf 1761367)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 103914386137229) (lf 7896071238244798824472) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 1130517865075179532) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 9127198728) (lf 15101321375) (lf 15101321375))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57727112241189) (lf 7527046288075924013086) (lf 57727112241189) (lf 57727112241189)) (node (lf 13356277897) (lf 1130534358286712852) (lf 13356277897) (lf 13356277897)) (node (lf 7449927719) (lf 7674674279463350894614) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 11543085091) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026184060943) (lf 7895990184446622285868) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395921) (lf 1130533259848810532) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662517) (lf 91266444820518) (lf 16443662517) (lf 16443662517))) (node (node (lf 47830836387863) (lf 6420241635954756255760) (lf 47830836387863) (lf 47830836387863)) (node (lf 16577257623) (lf 8265105227498765598796) (lf 16577257623) (lf 16577257623)) (node (lf 135804653068487) (lf 1071964473856475204) (lf 135804653068487) (lf 135804653068487)) (lf 3457297))) (node (node (node (lf 2617368583) (lf 3244369) (lf 2617368583) (lf 2617368583)) (node (lf 999903581552459918) (lf 7895918118056491204636) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 1130485979371716622) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441489) (lf 1153035862943596552) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112709673787531) (lf 774698305241579536) (lf 112709673787531) (lf 112709673787531)) (node (lf 57728185999369) (lf 8265006123018195828766) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 85222218334230) (lf 15772262603) (lf 15772262603)) (node (lf 197919140249640) (lf 12348489776) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 114358941237384) (lf 963882476215304227) (lf 114358941237384) (lf 114358941237384)) (node (lf 26941189333009) (lf 112161729380396) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430150867) (lf 137999850209318) (lf 14430150867) (lf 14430150867)) (node (lf 17249001717) (lf 130849266532400) (lf 17249001717) (lf 17249001717))) (node (node (lf 10671546503) (lf 7527136352371890192400) (lf 10671546503) (lf 10671546503)) (node (lf 1515701) (lf 1130484879457419272) (lf 1515701) (lf 1515701)) (node (lf 123709622509781) (lf 1130534361642156102) (lf 123709622509781) (lf 123709622509781)) (lf 3522845)))) (node (node (node (node (lf 286727) (lf 3211569) (lf 286727) (lf 286727)) (node (lf 10330573028832560971784) (lf 86871619387416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516139) (lf 1130533257969762312) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 140754334449752) (lf 1810635) (lf 1810635))) (node (node (lf 9740061023700435124228) (lf 3473761) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125905424130181) (lf 7084360458003596869660) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 1062934733740933134) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 135249460641806) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 954870333855924252) (lf 1171471) (lf 1171471)) (node (lf 26941055131685) (lf 7084333443002902364200) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 13288824902) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 135253218738246) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509573) (lf 7526956208386795044880) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339638464533) (lf 8265096203806836424750) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 138004547862576) (lf 134704738771141) (lf 134704738771141)) (lf 25502253116))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 237595) (lf 94568200896536) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 1130493675819008012) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 140754334679156) (lf 14832804045) (lf 14832804045))) (node (node (lf 92919001391241) (lf 3195245) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745435815) (lf 117658213859356) (lf 11745435815) (lf 11745435815)) (node (lf 117111747289221) (lf 882790749048438804) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 17181081620) (lf 15906676933) (lf 15906676933))) (node (node (lf 783705509597364358) (lf 918841537642201128) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 130304812884133) (lf 7896125290236420390952) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436399631) (lf 2097307) (lf 5436399631) (lf 5436399631)) (node (lf 7852679219) (lf 828752495148138532) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626117) (lf 6641539514444890226704) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 1130538758749208632) (lf 65426915254295) (lf 65426915254295)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 990895282651873420) (lf 112160387203096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 137998105378828) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 9127657480) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 42333143932939) (lf 3391869) (lf 42333143932939) (lf 42333143932939)) (node (lf 31338833174537) (lf 94568603549726) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564335813) (lf 738675561106538518) (lf 14564335813) (lf 14564335813)) (node (lf 16577847527) (lf 101166076067876) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389073414974177288) (lf 13087653934) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015105872015) (lf 7527082324569524437036) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 91269867372582) (lf 14027432081) (lf 14027432081)) (node (lf 16443416757) (lf 140748629278758) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421443301523) (lf 7822194185559232315408) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107986675349635222) (lf 123159530176596) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8191327264458147414166) (lf 1107993270875504708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195157))) (node (node (node (lf 79187223900077411688054791) (lf 3359063) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 352291) (lf 7084306414808068325404) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 747682759824424974) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 9395634188) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 86321394720901) (lf 918841536031588368) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716168319113) (lf 8265060166213724373022) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 1130534358420930582) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 14496235568) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 13691805772) (lf 3422740499) (lf 3422740499)) (node (lf 35737416605713) (lf 8265105209906579554348) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 1130534359494672422) (lf 14430134419) (lf 14430134419)) (node (lf 17249001657) (lf 7674728341350577111096) (lf 17249001657) (lf 17249001657))) (node (node (lf 7895918115861830975622) (lf 8265060158517142978576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 738675560167014408) (lf 12416524441) (lf 12416524441)) (node (lf 15101272279) (lf 1130522267685158992) (lf 15101272279) (lf 15101272279)) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 101715094462601) (lf 7084306412609045069848) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834534455200006170) (lf 1130537656016338952) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827019) (lf 138004682096744) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432583) (lf 3162467) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229436549) (lf 7822284264148849655836) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 1107970730014720014) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 140747018207246) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750411) (lf 13087506460) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926672416805) (lf 8264925063722461151272) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793800333) (lf 14496235547) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 14496366680) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657363) (lf 6198808649475800924176) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 123156980039726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 121510330671253) (lf 138005219033136) (lf 121510330671253) (lf 121510330671253)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 1286299) (lf 7895990173451506008088) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 137998104920076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 6789041405042750504968) (lf 1826911) (lf 1826911))) (node (node (lf 6198790635083801870468) (lf 3162479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503532199) (lf 7084306415907579953182) (lf 15503532199) (lf 15503532199)) (node (lf 5839052807) (lf 936833944576983060) (lf 5839052807) (lf 5839052807)) (node (lf 15369543845) (lf 140747420860436) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187857) (lf 11275624488) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 8265096200508301541416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449665551) (lf 137999715532836) (lf 7449665551) (lf 7449665551)) (node (lf 9224480056519836713138) (lf 90166933192740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6641530511650192507012) (lf 86871082516496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 112163071557696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 936856485035114564) (lf 65426780905495) (lf 65426780905495)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 52228882882575) (lf 117657945423896) (lf 52228882882575) (lf 52228882882575)) (node (lf 12684992669) (lf 1130534357749841932) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818512) (lf 747672308155727880) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 26940786647049) (lf 95668115193886) (lf 26940786647049) (lf 26940786647049)) (node (lf 118761216065732) (lf 137998776008726) (lf 118761216065732) (lf 118761216065732)) (node (lf 16577781927) (lf 135250937036836) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 12080144436) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 7527136367765052981292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206673) (lf 1130511269750145062) (lf 15101206673) (lf 15101206673)) (node (lf 205616661282918) (lf 140749836845104) (lf 205616661282918) (lf 205616661282918))) (node (node (lf 10671562903) (lf 7527055287578597376016) (lf 10671562903) (lf 10671562903)) (node (lf 35737953542185) (lf 137998775836694) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798001593970114710) (lf 1130517868967493702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375385))) (node (node (node (lf 13355786375) (lf 3227993) (lf 13355786375) (lf 13355786375)) (node (lf 1400995) (lf 8264898035527627112476) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 137998239137806) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 9396092940) (lf 876647) (lf 876647))) (node (node (lf 112710479126669) (lf 13087408144) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166412513416) (lf 116558836432926) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928551710733) (lf 11007123492) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 16375513136) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 1008923977362178134) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8264952088618760306734) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 138001057775664) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443449529) (lf 1153035866164822072) (lf 16443449529) (lf 16443449529))) (node (node (lf 48929945346069) (lf 123154966773776) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703129) (lf 137997836484616) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272277) (lf 1130534362313244752) (lf 15101272277) (lf 15101272277)) (lf 3309861)))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 119309428007049) (lf 8264898033328603856920) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548443) (lf 698136016963354636) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 17181925480) (lf 2056403) (lf 2056403))) (node (node (lf 10268778631) (lf 3178857) (lf 10268778631) (lf 10268778631)) (node (lf 8412526037914533249156) (lf 7822338307344378200092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512599404548) (lf 10403086356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 90169885884436) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387275) (lf 810734798842003486) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307651620) (lf 7822230227550390878248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 2056296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960209) (lf 135255768875116) (lf 16040960209) (lf 16040960209))) (node (node (lf 117108525670547) (lf 7084252365015470014480) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 8265006135112823734324) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 1130512370469748792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 1286173) (lf 8264952076524132401176) (lf 1286173) (lf 1286173)) (node (lf 532541) (lf 1130511268005314572) (lf 532541) (lf 532541)) (node (lf 778327) (lf 82472499068936) (lf 778327) (lf 778327))) (node (node (lf 9597722763) (lf 3195253) (lf 9597722763) (lf 9597722763)) (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 85222084116500) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 118757322850326) (lf 7986815079) (lf 7986815079))) (node (node (lf 26939175854089) (lf 878297596391964716) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189349415) (lf 123156577386536) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1130512369127571492) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 828752498369429540) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957683957892) (lf 7527028265980833103888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416606375) (lf 8265105220901695832128) (lf 12416606375) (lf 12416606375)) (node (lf 135804250415303) (lf 107762542248004) (lf 135804250415303) (lf 135804250415303)) (lf 3244301))) (node (node (node (lf 1543577607) (lf 3359055) (lf 1543577607) (lf 1543577607)) (node (lf 105014031999119) (lf 6641539521041959993372) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 1130538755796418572) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 1098953083654111240) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 80999653353768227677749252) (lf 878287698908119056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 98966650126366) (lf 57727112224777) (lf 57727112224777)) (node (lf 118761216065672) (lf 891797948437413910) (lf 118761216065672) (lf 118761216065672)) (node (lf 1621353597059760168) (lf 11140923430) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 79724123619464) (lf 12885426211) (lf 79724123619464) (lf 79724123619464)) (node (lf 26941189365801) (lf 105564659515436) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 1130517866820010022) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 972891874627551280) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429659287) (lf 7527082309176361648144) (lf 14429659287) (lf 14429659287)) (node (lf 1405154423310975000) (lf 138005219033115) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287348761) (lf 138001997692998) (lf 53332287348761) (lf 53332287348761)) (lf 3391773))) (node (node (node (lf 11208417415) (lf 3440987) (lf 11208417415) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 7527046286976412385308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 891797947900542990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 17181016076) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 10201096216) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 6420241649148895789096) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1269808) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 12348883000) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 7896071250339426730030) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 138001997414448) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153056760913395896) (lf 1153040265016705092) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 31337759285257) (lf 7526974227183351070744) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 1130511267736879112) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 140754334384208) (lf 14564368537) (lf 14564368537)) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3506477) (lf 155653) (lf 155653)) (node (lf 10330573011789929414664) (lf 7526983234382605828120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499763) (lf 85221278810120) (lf 499763) (lf 499763)) (node (lf 1558297153620230170) (lf 1130534362850115672) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 22541129293831) (lf 3375457) (lf 22541129293831) (lf 22541129293831)) (node (lf 125905692598437) (lf 7895990175650529263644) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 1130522263255973902) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 9529851918) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980976582794) (lf 878296495806578716) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15771984011) (lf 8264916056523206393896) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 13154607172) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 134153572876356) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190542357) (lf 6346364587667236257808) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 8265060175009817395246) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 10402725936) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056427))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 972878684850667656) (lf 7822194189957278826520) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056383) (lf 1130485979237498892) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 1130537662861443182) (lf 15101305045) (lf 15101305045))) (node (node (lf 92919001325701) (lf 3342697) (lf 92919001325701) (lf 92919001325701)) (node (lf 10847144907794660253730) (lf 8265096193911231774748) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 13758931077) (lf 137998641790996) (lf 13758931077) (lf 13758931077)) (node (lf 7852564549) (lf 118757188632596) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 783718705078321192) (lf 96217938911367) (lf 96217938911367)) (node (lf 95119232770189) (lf 8265006128515753967656) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436432455) (lf 16509747227) (lf 5436432455) (lf 5436432455)) (node (lf 17181819088) (lf 7305658340891777351716) (lf 17181819088) (lf 17181819088))) (node (node (lf 99516071190661) (lf 6198817656675055681552) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 116560312827956) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 1071957876786708536) (lf 48934106587207) (lf 48934106587207)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 846763051944411276) (lf 8265006119719660945432) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499757) (lf 972862741059141644) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 101164197019656) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 31339370061863) (lf 7822194193255813709854) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564335815) (lf 1130537656821645332) (lf 14564335815) (lf 14564335815)) (node (lf 7986798663) (lf 7969930271034297679894) (lf 7986798663) (lf 7986798663))) (node (node (lf 44533509398541) (lf 11543273516) (lf 44533509398541) (lf 44533509398541)) (node (lf 61026049777679) (lf 8264925065921484406828) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791060496) (lf 1071946881670430756) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 134706483601589) (lf 1098969576328527910) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 47830836371475) (lf 6641602564839673528336) (lf 47830836371475) (lf 47830836371475)) (node (lf 855785096216887446) (lf 117661435084876) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122609976533143) (lf 1130534361507938372) (lf 122609976533143) (lf 122609976533143)) (lf 3490065))) (node (node (node (lf 2617434119) (lf 3391829) (lf 2617434119) (lf 2617434119)) (node (lf 8191210140077751713934) (lf 86871887822876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564847) (lf 10403037198) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005191888) (lf 78074720927756) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 95118293049483) (lf 878296495001272336) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716168335525) (lf 105563719991326) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980235) (lf 137998776467478) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 13153894448) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358941221000) (lf 1008918477656555596) (lf 114358941221000) (lf 114358941221000)) (node (lf 35737416622097) (lf 7896161321232462676012) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309199059) (lf 1062940781927301158) (lf 16309199059) (lf 16309199059)) (node (lf 16577896665) (lf 134148204068912) (lf 16577896665) (lf 16577896665))) (node (node (lf 118208171532423) (lf 7822284257551779889168) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526441) (lf 1130485978969063432) (lf 12953526441) (lf 12953526441)) (node (lf 14564384981) (lf 1098987171132375110) (lf 14564384981) (lf 14564384981)) (lf 3359007)))) (node (node (node (node (lf 548871) (lf 3244337) (lf 548871) (lf 548871)) (node (lf 84122774184073) (lf 6346436649659320827928) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 1071941932593037320) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 129752774836328) (lf 2056413) (lf 2056413))) (node (node (lf 9740061028098481635332) (lf 3490145) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 99517413499013) (lf 8264952078723155656732) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1130533258372415502) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 17181032462) (lf 1925283) (lf 1925283))) (node (node (lf 25840603766799) (lf 963877533110681628) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926672416811) (lf 7527055300772736909352) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724033677) (lf 16845946950) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 118761215164496) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 7822104113566684741648) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864357) (lf 116559910174766) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307415701) (lf 130852286480432) (lf 119311307415701) (lf 119311307415701)) (lf 208914994790460))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 253979) (lf 7084333434206809341976) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 747682759690207244) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 76974940848136) (lf 14832803997) (lf 14832803997))) (node (node (lf 10268844169) (lf 3244397) (lf 10268844169) (lf 10268844169)) (node (lf 96218610196615) (lf 123155772080156) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172895966150788) (lf 1130511268542185492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 738671709728833556) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206245908618) (lf 954870334661230632) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 130303739076749) (lf 8265060171711282511912) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747471) (lf 2097403) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 882795691481890852) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670533) (lf 7084261372214724771856) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322458773) (lf 7822338327135587500096) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 140754334187576) (lf 65426781003847) (lf 65426781003847)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 8117414155484147122316) (lf 7896161310237346398232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 1062934733606715404) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457315920) (lf 135249057988616) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42332338626565) (lf 3416479) (lf 42332338626565) (lf 42332338626565)) (node (lf 57728185999399) (lf 7084333437505344225310) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027366537) (lf 747682760361295894) (lf 14027366537) (lf 14027366537)) (node (lf 16040911047) (lf 108862657576996) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 1008905279020367907) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131404458746023) (lf 7822230229749414133804) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206733) (lf 137999849750566) (lf 15101206733) (lf 15101206733)) (node (lf 134705544077493) (lf 936849882931986480) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10268893331) (lf 8264916043329066860560) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974287171734) (lf 123159664394326) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061571222) (lf 1130538759554515012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277077))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 417827) (lf 7527028272577902870556) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 1130494775464869902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564909264) (lf 101164465455116) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 95117487743109) (lf 954870333050617872) (lf 95117487743109) (lf 95117487743109)) (node (lf 828755251310133384) (lf 112160789856286) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388921925) (lf 1098963531296833558) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 852016) (lf 15906726059) (lf 15906726059))) (node (node (lf 82814444134824463330082835) (lf 1008922877850550356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416572945) (lf 117659287601196) (lf 35737416572945) (lf 35737416572945)) (node (lf 16309182611) (lf 1098969578946330662) (lf 16309182611) (lf 16309182611)) (node (lf 16577667257) (lf 1153029269094957112) (lf 16577667257) (lf 16577667257))) (node (node (lf 1253401) (lf 112159850332176) (lf 1253401) (lf 1253401)) (node (lf 1515689) (lf 747682759421771784) (lf 1515689) (lf 1515689)) (node (lf 1777879) (lf 114359612014672) (lf 1777879) (lf 1777879)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 1204357) (lf 1204357)) (node (lf 101715094446217) (lf 7527028270378879615000) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 1107970729612066824) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 138005084799080) (lf 2056415) (lf 2056415))) (node (node (lf 92918464454791) (lf 3195235) (lf 92918464454791) (lf 92918464454791)) (node (lf 6641602578041397330052) (lf 7896071240443822080028) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412128261) (lf 1130538755930636302) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 7674674275065304383502) (lf 1876069) (lf 1876069))) (node (node (lf 2080497675) (lf 878294296917508126) (lf 2080497675) (lf 2080497675)) (node (lf 59926672416781) (lf 95668786282536) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 14496784472) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 135254426697816) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 6346382602065745772560) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 7527136372163099492404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 882806692436803640) (lf 134704470204565) (lf 134704470204565)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 1302683) (lf 8264925054926368129048) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 828747552983023628) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1152999579059339272) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 11745419399) (lf 7527028273677414498334) (lf 11745419399) (lf 11745419399)) (node (lf 56630687883271) (lf 1130517865612050452) (lf 56630687883271) (lf 56630687883271)) (node (lf 1099008066820014244) (lf 7969930269934786052116) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9346855575561) (lf 11274838056) (lf 9346855575561) (lf 9346855575561)) (node (lf 1062952877763674252) (lf 116559507521576) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879407054918) (lf 828752501791981604) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2007157) (lf 1071946878650023972) (lf 2007157) (lf 2007157))) (node (node (lf 7822122132367603810436) (lf 6346436645261274316816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 7896161332227578953792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 1130517868833275972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10551960965571011592206) (lf 123155503644696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864795044384964764) (lf 1098963530625744908) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 193520556769360) (lf 828737101985349640) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 24740957888517) (lf 3539325) (lf 24740957888517) (lf 24740957888517)) (node (lf 57727649128485) (lf 7084360459103108497438) (lf 57727649128485) (lf 57727649128485)) (node (lf 972891882010476680) (lf 1130504671606538262) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15503777959) (lf 17181212708) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 13087703092) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071952929991475342) (lf 7822284272944942678060) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712273) (lf 891803996086911014) (lf 1712273) (lf 1712273)) (node (lf 1684411689229664342) (lf 140750642249776) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 118208171548823) (lf 8264925050528321617936) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 2056219) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 972886381565771846) (lf 1777753) (lf 1777753)) (lf 3408153))) (node (node (node (lf 10134610055) (lf 3277145) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 92369446043676) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 1130504671069667342) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942187) (lf 129751768203276) (lf 942187) (lf 942187))) (node (node (lf 112711552868493) (lf 918841536568459288) (lf 112711552868493) (lf 112711552868493)) (node (lf 101166412497032) (lf 8265105202209998159902) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928820162629) (lf 11141341222) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 16509747248) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 98967723868206) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 107762541953072) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248755897) (lf 7969885260326791331908) (lf 17248755897) (lf 17248755897))) (node (node (lf 31337759301641) (lf 6346382606463792283672) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526453) (lf 828747552714588168) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 1130537660848177232) (lf 15101272277) (lf 15101272277)) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 828746454143238280) (lf 92369177608216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056381) (lf 1130481581190922252) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 1071986464089030764) (lf 1728667) (lf 1728667))) (node (node (lf 11342520455) (lf 3211625) (lf 11342520455) (lf 11342520455)) (node (lf 8412526040113556504708) (lf 7896125283639350624284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 738675560972320788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 9932505108) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (node (lf 90673421184014633310388236) (lf 8264952085320225423400) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707800064226900869260) (lf 15838961772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936145) (lf 135255903092846) (lf 17248936145) (lf 17248936145))) (node (node (lf 117110136283283) (lf 7526974222785304559632) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 105565196386356) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 1130517868027969592) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 10478020865789331144716) (lf 98966247473176) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 891797947766325260) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 7674521149379438624776) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624254603) (lf 3162487) (lf 13624254603) (lf 13624254603)) (node (lf 26940786663461) (lf 6420241643651337650206) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 137998642249748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 135249997512726) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898505) (lf 878307491996762156) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189349391) (lf 7084333445201925619756) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223437) (lf 972867689868099620) (lf 6510223437) (lf 6510223437)) (node (lf 7852433461) (lf 891802893152731172) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309060) (lf 7822176171160722800656) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819308711) (lf 117660629778496) (lf 12819308711) (lf 12819308711)) (node (lf 119311441649815) (lf 138001863475268) (lf 119311441649815) (lf 119311441649815)) (lf 3293453))) (node (node (node (lf 2617319431) (lf 3408207) (lf 2617319431) (lf 2617319431)) (node (lf 855771350710796430) (lf 7084261378811794538524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 140754333827084) (lf 4228243487) (lf 4228243487)) (node (lf 123709890961617) (lf 140746615554056) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000834017446539126980612) (lf 756694357259911184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339370061833) (lf 7527136360068471586846) (lf 31339370061833) (lf 31339370061833)) (node (lf 118761216049288) (lf 1130512368188047382) (lf 118761216049288) (lf 118761216049288)) (node (lf 1621353597059760168) (lf 130853024677926) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 936828446616682632) (lf 12885450816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416622125) (lf 7822338316140471222316) (lf 35737416622125) (lf 35737416622125)) (node (lf 7718215763) (lf 972868789379727398) (lf 7718215763) (lf 7718215763)) (node (lf 2023655) (lf 114356189265968) (lf 2023655) (lf 2023655))) (node (node (lf 10671546515) (lf 7822230214356251344912) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 698134917183275016) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332377) (lf 1062958374113345606) (lf 53332287332377) (lf 53332287332377)) (lf 3440925))) (node (node (node (lf 13355901063) (lf 3473755) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414891845003001860) (lf 7895981168451274506268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 1130512367651176462) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 7969930265536739541004) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234443) (lf 6641602578033813061672) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 2056240) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726093) (lf 134152767569976) (lf 15906726093) (lf 15906726093))) (node (node (lf 29139004465171) (lf 15033983072) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308936883) (lf 8265006131814288850990) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 114359611818032) (lf 64327403610133) (lf 64327403610133)) (node (lf 135256306548920) (lf 1153035867104346182) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 48929945329673) (lf 7895909108658213191704) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526441) (lf 891797947497889800) (lf 12953526441) (lf 12953526441)) (node (lf 1843417) (lf 118757658525784) (lf 1843417) (lf 1843417)) (lf 3326247))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 286725) (lf 286725)) (node (lf 10330573028832560988180) (lf 7822131139562495524888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499755) (lf 137997836943368) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 1130537661385048152) (lf 1827037) (lf 1827037))) (node (node (lf 22541666230281) (lf 3408225) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517145063557) (lf 8264925057125391384604) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 85221681463310) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 114358739402766) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980775231620) (lf 878297595318222876) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 94569274638376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 16845930564) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 135253084520516) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801155093) (lf 6641512492847125954576) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 112161863598126) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319301) (lf 16845176880) (lf 134704470319301) (lf 134704470319301)) (lf 208914994790460))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 972878684850651272) (lf 7895981166252251250712) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 10403020812) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1108016360619688046) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268778629) (lf 3457387) (lf 10268778629) (lf 10268778629)) (node (lf 88859811084653856798556166) (lf 116558702215196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295801989) (lf 828747553519894548) (lf 14295801989) (lf 14295801989)) (node (lf 6778560549) (lf 134150351650836) (lf 6778560549) (lf 6778560549))) (node (node (lf 6420178585566483398790) (lf 878297596123529256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130303739125925) (lf 105564391079976) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005703) (lf 16510050422) (lf 6376005703) (lf 6376005703)) (node (lf 17181802704) (lf 747687705076613156) (lf 17181802704) (lf 17181802704))) (node (node (lf 117108257235077) (lf 6346391609265000529936) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 8265105214304626065460) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 1130534360702631992) (lf 65426915254343) (lf 65426915254343)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 990878240020267148) (lf 105563317338136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499741) (lf 1130522263121756172) (lf 499741) (lf 499741)) (node (lf 123160269340830) (lf 114358336749576) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 15944059559947) (lf 3219847) (lf 15944059559947) (lf 15944059559947)) (node (lf 26940786663433) (lf 7895981169550786134046) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027382921) (lf 140754333892628) (lf 14027382921) (lf 14027382921)) (node (lf 7986798631) (lf 91270471270436) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398537) (lf 13087637548) (lf 44533509398537) (lf 44533509398537)) (node (lf 96218744414351) (lf 95669054717996) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206733) (lf 1098968479434702884) (lf 15101206733) (lf 15101206733)) (node (lf 16443547861) (lf 828753597881057318) (lf 16443547861) (lf 16443547861))) (node (node (lf 10256777027746147745798) (lf 7084324422609508073488) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287270054) (lf 123158993305676) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804116066455) (lf 1098986071620747332) (lf 135804116066455) (lf 135804116066455)) (lf 3522833))) (node (node (node (lf 4764917767) (lf 3424597) (lf 4764917767) (lf 4764917767)) (node (lf 303139) (lf 6420223628153316507676) (lf 303139) (lf 303139)) (node (lf 1564831) (lf 16845488142) (lf 1564831) (lf 1564831)) (node (lf 1013431976714764496) (lf 90169349013516) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112710479093899) (lf 878300893047848976) (lf 112710479093899) (lf 112710479093899)) (node (lf 92919941079177) (lf 7822338308443889827870) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 1130533258909286422) (lf 15772246155) (lf 15772246155)) (node (lf 7315742795) (lf 13288128560) (lf 7315742795) (lf 7315742795))) (node (node (lf 1204243) (lf 1008918479804039244) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 8265096202707324796972) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1130533259983028262) (lf 14295916691) (lf 14295916691)) (node (lf 16577896633) (lf 17180721200) (lf 16577896633) (lf 16577896633))) (node (node (lf 14429708439) (lf 8265006115321614434320) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 10402988040) (lf 12953526425) (lf 12953526425)) (node (lf 14564384981) (lf 1130537660177088582) (lf 14564384981) (lf 14564384981)) (lf 3408159)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101715094462613) (lf 6420223625954293252120) (lf 101715094462613) (lf 101715094462613)) (node (lf 417835) (lf 1130534357481406472) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 138004547862632) (lf 1810587) (lf 1810587))) (node (node (lf 9740061028098951421958) (lf 3514795) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 125906229502117) (lf 98966515908636) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1071941932995690510) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 891790796242944014) (lf 1990851) (lf 1990851))) (node (node (lf 2080514063) (lf 1008913529384468508) (lf 2080514063) (lf 2080514063)) (node (lf 33538393350181) (lf 7822203205952626606120) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 13959913552) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 135253889826896) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980732527781374738436) (lf 83572547584016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325255864341) (lf 8265105211006091182126) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 138004682096688) (lf 134704738771093) (lf 134704738771093)) (lf 2105569))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 221203) (lf 7527055291976643887128) (lf 221203) (lf 221203)) (node (lf 2056363) (lf 1130494775330652172) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 78074452492296) (lf 14832738461) (lf 14832738461))) (node (node (lf 11342585993) (lf 3309933) (lf 11342585993) (lf 11342585993)) (node (lf 127005338443943) (lf 6346436652957855711262) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 891797948303196180) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 828743699055116308) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206245908614) (lf 963877533915988008) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 846771849111306380) (lf 112161460944936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449698375) (lf 747687708499165220) (lf 7449698375) (lf 7449698375)) (node (lf 16443662547) (lf 891802890870849572) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136348821) (lf 7526983229984559317008) (lf 117110136348821) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 7896125303430559924288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 891820488761327684) (lf 47834326425623) (lf 47834326425623)) (lf 3358983))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 1302559) (lf 8265096191712208519192) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 1130533258238197772) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 17180983304) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112241161) (lf 7895990176750040891422) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564237449) (lf 1130494776001740822) (lf 14564237449) (lf 14564237449)) (node (lf 16040911015) (lf 114360215797796) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 1008913530995081268) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 131403384938639) (lf 8264952087519248678956) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 1130504672680280102) (lf 14027432081) (lf 14027432081)) (node (lf 1103514964915290292) (lf 972878680487821360) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118207768879251) (lf 94567664025616) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989973884518550) (lf 137997836312584) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076770979996205891734) (lf 140754334285892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391))) (node (node (node (lf 10134560903) (lf 3178841) (lf 10134560903) (lf 10134560903)) (node (lf 1351843) (lf 7822176177757792567324) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 78068547018766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214430691536) (lf 107761535320076) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112709673787525) (lf 1008913528579162128) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166412513444) (lf 7896161313535881281566) (lf 101166412513444) (lf 101166412513444)) (node (lf 59928551710789) (lf 1130537656955863062) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 15838576688) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 123156845821996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1130537658029604902) (lf 1744981) (lf 1744981)) (node (lf 17248985305) (lf 7969930289725995352120) (lf 17248985305) (lf 17248985305))) (node (node (lf 13745439023113) (lf 116557896908816) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515673) (lf 1130494775062216712) (lf 1515673) (lf 1515673)) (node (lf 14564384921) (lf 138002668781648) (lf 14564384921) (lf 14564384921)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1335429) (lf 1335429)) (node (lf 119307280490633) (lf 7822176175558769311768) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548467) (lf 1130538755527983112) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 135250333057128) (lf 1826971) (lf 1826971))) (node (node (lf 9731907719) (lf 3309923) (lf 9731907719) (lf 9731907719)) (node (lf 8412526040113757855906) (lf 8265006121918684200988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565911115702338) (lf 698140415546802196) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315726437) (lf 1153035863346249742) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154370575) (lf 774708756708950046) (lf 3154370575) (lf 3154370575)) (node (lf 59926403915789) (lf 7084360464600666636328) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 16846094424) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407344877742) (lf 17181638744) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235091) (lf 6420169578360718196752) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025196665124454420) (lf 7822284277342989189172) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406084) (lf 1130511270958104632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 1269907) (lf 95667712540696) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 1130504670935449612) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 81372987424776) (lf 794719) (lf 794719))) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 15503581351) (lf 7895963155152276619294) (lf 15503581351) (lf 15503581351)) (node (lf 12027736550504384708614) (lf 972862741596012564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 10066722838) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854093) (lf 13087604776) (lf 26939175854093) (lf 26939175854093)) (node (lf 1062952877763625100) (lf 8265105207707556298792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423588385046542) (lf 882795697320525860) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7852679253) (lf 1107975676205858852) (lf 7852679253) (lf 7852679253))) (node (node (lf 7822230220957885309074) (lf 6420223621556246741008) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 8265096213702441074752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 972885282054144068) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3490125) (lf 1105927) (lf 1105927)) (node (lf 10551960982613777399830) (lf 6198817663272125448220) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 1130537656284774412) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 972852292208689160) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42333143932933) (lf 3383707) (lf 42333143932933) (lf 42333143932933)) (node (lf 31338833158153) (lf 7527082316872943042590) (lf 31338833158153) (lf 31338833158153)) (node (lf 114362498449544) (lf 882790749182656534) (lf 114362498449544) (lf 114362498449544)) (node (lf 1108016365720617126) (lf 11140464678) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 114908697059465) (lf 918839882200670272) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176664260750) (lf 7896071249239915102252) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206673) (lf 1130512369261789222) (lf 15101206673) (lf 15101206673)) (node (lf 16577880279) (lf 936857579513495600) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893319) (lf 95667175669776) (lf 10268893319) (lf 10268893319)) (node (lf 31339638497305) (lf 137999849668635) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348821) (lf 1130522267014070342) (lf 53332287348821) (lf 53332287348821)) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 1351717) (lf 6420241642551826022428) (lf 1351717) (lf 1351717)) (node (lf 1441187618913452080) (lf 882790748645785614) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 106994141370981130044981282) (lf 130851279847436) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049477) (lf 1008913529116033048) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154485291) (lf 117658348077086) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 16845684774) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 2097200) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 14362894422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920812058490978322) (lf 7527136368864564609070) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 64327135158293) (lf 138001863180336) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753999134936) (lf 1153035866970128452) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 48929945346057) (lf 6420169582758764707864) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973658265) (lf 1130504670667014152) (lf 101716973658265) (lf 101716973658265)) (node (lf 1777877) (lf 1130538760359821392) (lf 1777877) (lf 1777877)) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 972861642219094152) (lf 6420241640352802766872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 698139315498287116) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 1130534364192292972) (lf 2056395) (lf 2056395))) (node (node (lf 84122371432581) (lf 3228009) (lf 84122371432581) (lf 84122371432581)) (node (lf 1368103) (lf 8265060165114212745244) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 747682760227078164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 101165002326036) (lf 7852630117) (lf 7852630117))) (node (node (lf 96216999387271) (lf 13087522846) (lf 96216999387271) (lf 96216999387271)) (node (lf 90673421238059478307651596) (lf 98967321215016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 16846258284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919761) (lf 135256305746036) (lf 17248919761) (lf 17248919761))) (node (node (lf 86321931657349) (lf 7822122127965194256400) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 8265060178308352278580) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 1130522266074546232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 1279055281468424212) (lf 7527136356769936703512) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4094074909) (lf 1130512367516958732) (lf 4094074909) (lf 4094074909)) (node (lf 778271) (lf 90169080578056) (lf 778271) (lf 778271))) (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 31338833174565) (lf 6641602572536254922782) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027382981) (lf 1130533258775068692) (lf 14027382981) (lf 14027382981)) (node (lf 7047274535) (lf 828744798566744086) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398543) (lf 918828892922937388) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189316623) (lf 7527055302971760164908) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448785) (lf 90170356203556) (lf 5436448785) (lf 5436448785)) (node (lf 13724904574675183108148) (lf 1071946878650482724) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237015) (lf 7895963147455695224848) (lf 1237015) (lf 1237015)) (node (lf 12416508055) (lf 123158187999296) (lf 12416508055) (lf 12416508055)) (node (lf 135804116164807) (lf 1062957274601717828) (lf 135804116164807) (lf 135804116164807)) (lf 3375377))) (node (node (node (lf 4764803079) (lf 3457359) (lf 4764803079) (lf 4764803079)) (node (lf 999886538786652302) (lf 7526983236581629083676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581247) (lf 698139315632504846) (lf 1581247) (lf 1581247)) (node (lf 141302345474265) (lf 7674674271766769500168) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 86321394720907) (lf 878294295977984016) (lf 86321394720907) (lf 86321394720907)) (node (lf 57728186064937) (lf 7822284265248361283614) (lf 57728186064937) (lf 57728186064937)) (node (lf 630859) (lf 936833944711200790) (lf 630859) (lf 630859)) (node (lf 1621353597059760168) (lf 135251071254566) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 936828446616682632) (lf 13087801408) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 26941189365777) (lf 7896125292435443646508) (lf 26941189365777) (lf 26941189365777)) (node (lf 7718232147) (lf 1130522264866586662) (lf 7718232147) (lf 7718232147)) (node (lf 2023639) (lf 140751447654448) (lf 2023639) (lf 2023639))) (node (node (lf 118208171532435) (lf 8264952072126085890064) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622761) (lf 1130480481410842632) (lf 12416622761) (lf 12416622761)) (node (lf 1549287205854937112) (lf 1130533262130511942) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3473693))) (node (node (node (lf 13356032135) (lf 3490139) (lf 13356032135) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 8264916049926136627228) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 936833944174329870) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876163) (lf 1153040261258608652) (lf 1876163) (lf 1876163))) (node (node (lf 6346382602072256233604) (lf 756694358065217564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772000427) (lf 7084324435803647606824) (lf 15772000427) (lf 15772000427)) (node (lf 12248998395249496195084) (lf 12349300792) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906726061) (lf 135252279214136) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190509587) (lf 5756068777307456864272) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466515) (lf 105564793733166) (lf 1466515) (lf 1466515)) (node (lf 64327135043605) (lf 138002668585008) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753998905528) (lf 140751447851088) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 48932092846101) (lf 8264843990133075312664) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526425) (lf 1130512367248523272) (lf 12953526425) (lf 12953526425)) (node (lf 15101272217) (lf 138003205652568) (lf 15101272217) (lf 15101272217)) (lf 3162411))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 10330573028832560988168) (lf 7895918115857467949080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516147) (lf 1062934733338279944) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1130538760896692312) (lf 1810643) (lf 1810643))) (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229469349) (lf 95667980976156) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 137998239596558) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 130851414065166) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980976582788) (lf 918841536836894748) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1417261) (lf 6641611585233067819048) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 13288128539) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 17181474884) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465157) (lf 7084234350616960499728) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864371) (lf 7896161322331974303790) (lf 64325255864371) (lf 64325255864371)) (node (lf 117112149942421) (lf 129752774836272) (lf 117112149942421) (lf 117112149942421)) (lf 25502318652))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269787) (lf 8264916047727113371672) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 738675560435449868) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1130538762373087342) (lf 15101304989) (lf 15101304989))) (node (node (lf 11342520453) (lf 3178861) (lf 11342520453) (lf 11342520453)) (node (lf 10847144904496058220550) (lf 8265105201110486532124) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377247941) (lf 1130504671472320532) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 135249863294996) (lf 16443613413) (lf 16443613413))) (node (node (lf 711647915559436422) (lf 918826693899681832) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915460010125) (lf 7822338313941447966760) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747527) (lf 16846340214) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 8781397866791225835556) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136316053) (lf 6420178585559972954128) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 117659824472116) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1130537659237564472) (lf 48934106488855) (lf 48934106488855)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (node (lf 990895282651873428) (lf 7896125281440327368728) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 85221547245580) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 118756383326216) (lf 1843297) (lf 1843297))) (node (node (lf 42332338626571) (lf 3375485) (lf 42332338626571) (lf 42332338626571)) (node (lf 57727649128487) (lf 8264916051025648255006) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564253833) (lf 16845553686) (lf 14564253833) (lf 14564253833)) (node (lf 6912794663) (lf 11006246948) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035244958226898321416) (lf 918841538044854318) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131403384971431) (lf 7084360466799689891884) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712333) (lf 1107975678689460260) (lf 1712333) (lf 1712333)) (node (lf 16443547829) (lf 1153035864956862502) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777031044682629126) (lf 7527046280379342618640) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974287270038) (lf 117661971955796) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061571270) (lf 1130537660042870852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391763))) (node (node (node (lf 4765048839) (lf 3539285) (lf 4765048839) (lf 4765048839)) (node (lf 319523) (lf 6641584557038233780252) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 738675560569667598) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 91268860657676) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112711552835723) (lf 918813493921341456) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716168335497) (lf 7896125284738862252062) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053954476615417994) (lf 1071941933532561430) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13355938164705535279146) (lf 13959299120) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1543675923) (lf 13690830915) (lf 1543675923) (lf 1543675923)) (node (lf 26941055115281) (lf 116559775957036) (lf 26941055115281) (lf 26941055115281)) (node (lf 16309215443) (lf 1071947981182058534) (lf 16309215443) (lf 16309215443)) (node (lf 17249001689) (lf 140753461166128) (lf 17249001689) (lf 17249001689))) (node (node (lf 14429642887) (lf 105562780467216) (lf 14429642887) (lf 14429642887)) (node (lf 1581241) (lf 16845438984) (lf 1581241) (lf 1581241)) (node (lf 119311441764505) (lf 140754334302278) (lf 119311441764505) (lf 119311441764505)) (lf 3473695)))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 1106053) (lf 1106053)) (node (lf 119307280507029) (lf 6641584554839210524696) (lf 119307280507029) (lf 119307280507029)) (node (lf 352283) (lf 1098963530357309448) (lf 352283) (lf 352283)) (node (lf 1827027) (lf 130852286480488) (lf 1827027) (lf 1827027))) (node (node (lf 9740061028098951421956) (lf 3539297) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 125905692565637) (lf 7527136358968959959068) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 1130534357884059662) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 972855590743572494) (lf 1990819) (lf 1990819))) (node (node (lf 3154255887) (lf 10469531676) (lf 3154255887) (lf 3154255887)) (node (lf 26941055082509) (lf 7895990182247599030312) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 16846028880) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648378493627318318) (lf 17181573200) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 83418980840614172431630340) (lf 5829873768000938803216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 117659421818926) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 138005084799024) (lf 134705007206597) (lf 134705007206597)) (lf 2105537))) (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 221195) (lf 7822203197156533583896) (lf 221195) (lf 221195)) (node (lf 2056347) (lf 85221546786828) (lf 2056347) (lf 2056347)) (node (lf 1008927826794610844) (lf 639585917098639368) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 11342651529) (lf 3342701) (lf 11342651529) (lf 11342651529)) (node (lf 11342766215) (lf 6641584558137745408030) (lf 11342766215) (lf 11342766215)) (node (lf 6912925767) (lf 1130512368053829652) (lf 6912925767) (lf 6912925767)) (node (lf 16443547813) (lf 972858889278455828) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 11274616867) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877763674276) (lf 7896161319033439420456) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449862215) (lf 90170355744804) (lf 7449862215) (lf 7449862215)) (node (lf 16577880275) (lf 972867685371478052) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283269) (lf 7822131135164449013776) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 8265060184905422045248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427317907527) (lf 1130512371275055172) (lf 65427317907527) (lf 65427317907527)) (lf 3178761))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 34636696838159) (lf 116558433779736) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 1071941932861472780) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818520) (lf 738665108900970504) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339370061861) (lf 8264925058224903012382) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564335753) (lf 85222217875478) (lf 14564335753) (lf 14564335753)) (node (lf 16577781959) (lf 11006705700) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090457605734408) (lf 12080021539) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 855780147877691534) (lf 98967589650476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843409) (lf 882796796832153638) (lf 1843409) (lf 1843409)) (node (lf 2023543) (lf 101162049536048) (lf 2023543) (lf 2023543))) (node (node (lf 87421443301511) (lf 7084333429808762830864) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 137998641618964) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 936857584546742342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211543))) (node (node (node (lf 11208302727) (lf 3211609) (lf 11208302727) (lf 11208302727)) (node (lf 1368227) (lf 7895963154052764991516) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 85221681004558) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 114358605185036) (lf 843877) (lf 843877))) (node (node (lf 95118293082253) (lf 9664225296) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919873962120) (lf 8265096195010743402526) (lf 92919873962120) (lf 92919873962120)) (node (lf 42336231399437) (lf 1130538756467507222) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 15972810800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 14228676692) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 7084360467899201519662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972369477) (lf 1107976778201088038) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248985273) (lf 936849884542795832) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759301653) (lf 117657408552976) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703145) (lf 85221278351368) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564384921) (lf 1071971070926241872) (lf 14564384921) (lf 14564384921)) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 119309428007061) (lf 7895963151853741735960) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548459) (lf 140754333794312) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 138005219033192) (lf 1728715) (lf 1728715))) (node (node (lf 92919001325703) (lf 3342691) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412490009117514285188) (lf 105563585773596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953868503918561476612) (lf 1130485979774369812) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852597349) (lf 82473304375316) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365067) (lf 878296495940796446) (lf 87420906365067) (lf 87420906365067)) (node (lf 90671650296583557193433100) (lf 7527082322370501181480) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 1269864) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936173) (lf 16509747304) (lf 17248936173) (lf 17248936173))) (node (node (lf 99516339626131) (lf 6641530507245635469328) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 7896071253637961613364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117540287063797563540) (lf 891813891691561016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 1269899) (lf 7084360455804573614104) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 882790748511567884) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 666607514862911496) (lf 6510338079) (lf 6510338079))) (node (node (lf 2885804043) (lf 3178869) (lf 2885804043) (lf 2885804043)) (node (lf 8486285992611741450374) (lf 8264898036627138740254) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 1130522263658627092) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 108861718052886) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 783720904101576748) (lf 44531361898509) (lf 44531361898509)) (node (lf 1433647) (lf 117659019165736) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407054862) (lf 891802896575283236) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7852679221) (lf 140748494602276) (lf 7852679221) (lf 7852679221))) (node (node (lf 7822230218758660702340) (lf 7084306408210998558736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 116561118134336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 1130522266879852612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3539277) (lf 1006706695) (lf 1006706695)) (node (lf 10551960982613777399822) (lf 6346391615862070296604) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 1107970729880502284) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 74773770403848) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 42334217805837) (lf 878285499884830736) (lf 42334217805837) (lf 42334217805837)) (node (lf 57728185999397) (lf 8264952079822667284510) (lf 57728185999397) (lf 57728185999397)) (node (lf 118760544960648) (lf 1130511268676403222) (lf 118760544960648) (lf 118760544960648)) (node (lf 197919140266084) (lf 101166210285606) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114908697043081) (lf 1008913531800387648) (lf 114908697043081) (lf 114908697043081)) (node (lf 1071961176664227982) (lf 8265006130714777223212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 936839992360697894) (lf 1728595) (lf 1728595)) (node (lf 2023667) (lf 108858631045168) (lf 2023667) (lf 2023667))) (node (node (lf 118207768879239) (lf 7084360451406527102992) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953443865) (lf 138005084799003) (lf 35737953443865) (lf 35737953443865)) (node (lf 48934106603545) (lf 108862053875782) (lf 48934106603545) (lf 48934106603545)) (lf 3375389))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 29140078370853) (lf 7084324429206577840156) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304824) (lf 1130511268139532302) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 135249326424076) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 10200834072) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 123155906297886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 393243) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 118759604551736) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 15033720928) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 7822284274044454305838) (lf 1482931) (lf 1482931)) (node (lf 64327403610181) (lf 108862053597232) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753999134904) (lf 8781623064364780814404) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 48932092846103) (lf 7084252369413516525592) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416622761) (lf 882790748243132424) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 140751448268880) (lf 14564368537) (lf 14564368537)) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 972878684850667668) (lf 7084324427007554584600) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 1130484879725854732) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 1130537662727225452) (lf 1663131) (lf 1663131))) (node (node (lf 92918464454789) (lf 3260777) (lf 92918464454789) (lf 92918464454789)) (node (lf 56628003266567) (lf 112160655638556) (lf 56628003266567) (lf 56628003266567)) (node (lf 14295867589) (lf 1130494775867523092) (lf 14295867589) (lf 14295867589)) (node (lf 7315693637) (lf 107762072190996) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938927759) (lf 774711505823563816) (lf 96217938927759) (lf 96217938927759)) (node (lf 90673421238057828838834188) (lf 7527136365566029725736) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 15973179502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17181819116) (lf 747687701318516772) (lf 17181819116) (lf 17181819116))) (node (node (lf 99516339658901) (lf 8264843985735028801552) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573477) (lf 112162266251316) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834291348) (lf 138001058168888) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9463472261) (lf 9463472261)) (node (lf 1279055281468424204) (lf 7822284261949826400280) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 499765) (lf 936833944040112140) (lf 499765) (lf 499765)) (node (lf 15101321431) (lf 91268592222216) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3277175) (lf 13624270987) (lf 13624270987)) (node (lf 22542605918217) (lf 7084324430306089467934) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564253893) (lf 1071941933398343700) (lf 14564253893) (lf 14564253893)) (node (lf 7449927751) (lf 936831191234248726) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175837705) (lf 918841537910636588) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026184060967) (lf 7822203208151649861676) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223377) (lf 1062939682415673380) (lf 6510223377) (lf 6510223377)) (node (lf 16443662549) (lf 828753594659766310) (lf 16443662549) (lf 16443662549))) (node (node (lf 47830433718291) (lf 92368640737296) (lf 47830433718291) (lf 47830433718291)) (node (lf 16577405095) (lf 116561923440716) (lf 16577405095) (lf 16577405095)) (node (lf 118211661586583) (lf 1130533261996294212) (lf 118211661586583) (lf 118211661586583)) (lf 3408145))) (node (node (node (lf 1543626759) (lf 3539279) (lf 1543626759) (lf 1543626759)) (node (lf 999903581552459926) (lf 7822131141761518780444) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 698140415144149006) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 7969930263337716285448) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95117487743115) (lf 774708755769425936) (lf 95117487743115) (lf 95117487743115)) (node (lf 57727649128457) (lf 7896071241543333707806) (lf 57727649128457) (lf 57727649128457)) (node (lf 876619) (lf 1130522263792844822) (lf 876619) (lf 876619)) (node (lf 197919140266024) (lf 17181229094) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 114358941237388) (lf 954875284275494988) (lf 114358941237388) (lf 114358941237388)) (node (lf 35737416622121) (lf 8265060173910305767468) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839151123) (lf 91269867831334) (lf 5839151123) (lf 5839151123)) (node (lf 16577880279) (lf 140751984590896) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 98965710602256) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 698139315229851656) (lf 12416622745) (lf 12416622745)) (node (lf 1549291054346960920) (lf 1071965573368102982) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3539291) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 94568469331996) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441906360) (lf 1130517865209397262) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925351) (lf 90169483231246) (lf 1925351) (lf 1925351))) (node (node (lf 7526974222789667537028) (lf 878294296783290396) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452171) (lf 7527046293573482151976) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 16845832248) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307900154029) (lf 17181376568) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 15944596496389) (lf 5829855753602429288464) (lf 15944596496389) (lf 15944596496389)) (node (lf 1990835) (lf 7822338317239982850094) (lf 1990835) (lf 1990835)) (node (lf 12544182333624451366932) (lf 118757658394672) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 140753864687800)) (node (node (lf 48932092846089) (lf 85772107743256) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416524441) (lf 1130517864806744072) (lf 12416524441) (lf 12416524441)) (node (lf 1777817) (lf 1130533263338471512) (lf 1777817) (lf 1777817)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p35654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed21e4c3c9083a0f2a855c03f02a241d2818c2652061429613390a4a153099c16582a7208a1b7a853c26705920a94829808aa14b1af403182a6876f0a140d783b3876e10541d950a383a6190c2e550a1834218ac2cc509f8872110c5a34ec99d923a740fd8ef69d9307e40ff8ea29c7b38f47648ecf05aa3be2764c2d905c23b2271ece491c860b5c71e47518d721a5c39386d71132230c45d8750a13b09b40248292a137116431b858ea13305b40d850978a9e17ec8425095804203947d9509381a21e5c37b831d2123233c400c8b51001201641b8804a11f1aec36e508d8d620a6a845c0b901f9422623183c2a10f05b40f450858f1a19aa428c8511196216a841c82b114509e61328035062a09e2840c16d036d1f2636e8265062a00d43e4507f8f1e1c921fdc3fb20fb1e3c23e507b8cee19e438a8720a0f302e409450778172049283ac0b9020141ce0b680b9004d41be0cc906ea0e3117c802466d8912188c31284aa8cd719b4302866a9053104441b8828a0df18ac23a506d865e0cd417d80fe849308c4124506b87f611da834c0b901fd419e11b823101fd41962b18730a0c7211c45cc8c51171418605c812687370e6c0d8505f84e20bec013505d88be11da82dc48300ce12d282cc3770861415e13786cd0d21415615390539f5a1eba828c2e70d9a01bc15b504f81121fb63f6904d918a1ec2825c89d101722f440550498db6411e15290459f5a2262821c8c3100d410600d8021024d40fe17c834ea07b2334432c8c110c91cbe34887810e5e188213ec2651fd609f2464c45708d91e8e46487a3110a193a81dc43708dd12662408498908b230c4224ec5a0763b1476c82bb1d9d3b1616982c71d8940ee7638eeb05823b5281cc26504f140de16d8980a0671e04819503589021a6424c50338e5a1882818c3890d3600e413d502f8d321b7240ec3d90fea230c40e502d85f202f4092502ba056050c09a8e84a057398c09e8e6e9fcf05b40d9410789ba13f2081c1030022041a7d7c4651f5d163e2c7864e9de318a424f85189dcb08ac22d811504ad21ce2a387248fab115c439479788861bdc3c44795887218cc376c6510b1f11c412fc88b111a20ca11ec23304bd06ee114864f0af608f20dac1b5002606ea23fc26d00861abc1d282e9053111f623f841308f912ee010801b0c86049a24bc00d0f2e1e52096c6ed09cd020603d8080810723043ea400b801600047f340818916171436784ba800f017409f80071dc9002634d8278800f04fc02c8eb5000e04fc098805b00ae01547418ed51dde0d340044007827e05040038ee680131b4c245812d03ca12ea003c48b027e020c040805b00aa3b5436984c309763bac77485a1097a1adc7718009092e001c763856d0aee3a6c778816d009a0eac0ec81b68b0b16142c78620a0531adc36f44978016000424b502786fe10c2812c6290a39408e3a4877aa0430ddc1e2501f809e06da439c43908e11e6e3cd88730bb920864598820a03b12241368051004d406e2b685dca033405436e501785f20cb2458c8c3116132366478c8d0c414056809889a831b220442040078af2001c000818ca02723143f64fe582de10c2437c16d0fe701341d581b680131adc34c800900023f9436e80d10f93228c13c87a18f421fca060c2370181125e34c86dd1fc2126a0c6c5dd092e21bc46280cf0f9206327f3c5dd1fce126a7f8c8b310e51f8e7f887e2a0231b2c3698350a01f3f7c63747ab8fd219443d5888ea017402c3f14f938c4e3e4a806c451048d402e46a8882a01306ac0cc8026a00f06540d28026a00b0be41aa42478c56091a801c6290b2d400624584ba9fff122c36984ba9fdf08c47f74ffd889611ea7fdc83d0f7322f43dc4fe58d6e3f927fcc5ff1f013fb61188fec90b3235442c47cb91661f2a455c8bd1155206e3d5881a9fef231441d4ff58016000434f86f9093222ac45e883c90d32354434485d8fb222123d3c7a710b91ffe46587fe9fe73e844424ff191aa231a3d2c7a510d53fbe3168fed889609227f5c84111021fc27f4c4491f95125e0058001092e17747f3c83b118a21ba7cac62d1f293f9600580010d3212647f1c6dd1fc320ec462889a9fbf08cc11b81269fbb206446088cc9fb70be41a84fd99f1e23427ebc0c30de23f2a7eac0851c813f4e0d784a90b3d3f46224847687e30fc47cc4fcf81ee09227e6c27104e610c27e5c2f906653f267dc846e8ffb20bc3ecc8cb0fb11f0e7dc846c8f5320cc0a587938f521f0a17bc7930ffa0bda7e3c27f089a0cb2130c12304c1205e46588169f8b123424786209f8715642db4fc182ee1ccc2cc4fbf86ee3ef617c844d08613eee114823c9f733e844174fb7889e3ed60cf84749f670924122844f036d3ec61f482229f5f08cc0e8825e9f5b230c3fa412b8256006409648358f5620d2448c793112219d27d5c3e9012e3ea60ea82229f4f05b40134fa5846609827d1c5610b313e8646588c89f3f20b47cec8d50fc53e6e061833287df0fbc7ccc44708ed3e5e226832e9f2b08c407d8f9388a209227c8c457086e08a41ad8471019a20cc11f8f8f8f521f7a7c6c229019a08fc7c5c14b1f131f6446587be9f0f18d432842478462068412344758462091a239c475080211ca7c2c229086e08f27c1c22b0c6e116412a4f81815e08927bfc4e10a2d) (ReplayFast.packedGroup 6 0x3ffe0329100907f1c9c2e7875310ee20fa7fdc2dd142d3b2e1f284769cff3b2c73f4f3d8c9e20444424f338da20ada796c3010d213b2e8978eca9d9f164c2554ecb9d963b3c0378ffe9e57118423d4ecf9d9e39fa793c7490b293b3e8978ece9e471a7c05980370626036c7fd84989d9f3b347678f2300e23c9a767cecd1e5a01c42608f331e563b3a799c52b1e7a400416386cb1e653cb68238f2c9e770b1c89a4f2d9e5a44d479d514f89e640d28a6c6952179452e3ec8f84a293105c12451478d2a1b5a8a2c8411e49450e1d38594a28320543eb513f88be11e289ec6cb20013f3e7e78f8c9e5744d489e8f2aa26b44d47c6513d80c21a64153513b9fee44e644d86de9e4f14ac80086cb1e4d44de45086dea26b3eb43704f3d8a5640043658f3ca267066c0ba51318d2e1b72792c0371e4944be2948ecca25b1a8c24d4f359fc21252797cf2f0b523cd2895c699112944a619e82a4a2331d9c392510f88260f3286cc44b08e942d685a86de9e730de40ba4f2186fa05d2460c8c11e723c841638f28a19318b412250a78c52424e2cb86170a312186430883ca0ab0fb41e446e191321b7e370866f0dbd412627180c09a7334dc69c8620a08f3cec79182c71e593f4e7f0902e9f9f41148174fb3a05e1a6401d889b1fee126a7c6c061067a1af41524f2589ea40d246ac6970dc1232e06e8026918b19047d248c38c4e0912460c8c11e620b0c79248c185960b7478f48bf8d9a0ada45ec699211d1f2e3e5800c916b016c85348b385924152452c2311f65225e2208f8c912b1af4824488d8d2a4462445c6bd208d2206119910e8d8b016c362487f8886424a43ec057219121ee03390d88b63120c2d8439b82de0e6a004c2650011041e29d810690f318a47e942578456095a41bc62d1f9d09ee132827a847f08a411f423b845208ea24ac48109291276240849c84ab08ac12a42538456094a150c267054112d624184b4854b099c15242a384ce0a8a130c46704c11fa641b87e88fc320dc3f047c5906e1f12409c88d10252156446888a9057223442a479f90561e7a407c82b101d1ede41587b68f3b22043ce484b9102212a3ddc8810f751b9e45a86e690a722d442947c1916a1f0240cc8c11031204646588108f8f232c3e3416b919605aa40ac8d5102901a646a80688f3322cc3cc4877916622fa430c8bd10c10dd646283748f5b230c3d6479191861e42373c8a50dcd19d644b867490eb225433a460390fe180a413c8790c05209643d8602902b21d4301481390fa180a408c8770c05104641384108f8f2094208437590260dd23d6c81106e91e6640a837482d71f1c0b540698f5a01a2006c79900191e463c8800c8f3b1e74006479f8f3e0032872c23121c9432e03390caa11b09b484650658f02419213cc6a104f104b6246812c9dcb18f4772503185ae40c27e8c45f1fa13e4e1188f9282eb08d40ba47318f021cc2182c27106090ade13782b689cf123427342438462090a122c2310489092e118824a853709b414d429984da0a6214ac26d05290a5e13682968957122425546ef8f061bba149c26d05250976119825c84c708cc131425b8466096a893c4450f0d4496212841f0789448e0e48026854f1af413387fb054d0cd634c884122390cc61988417066944863ae877aa23f01c480050518c061044828887ca23b00ec8565049858e41227dfc4631f7d1f7e3ef841120a32234413434b84de41441a3834b216d446e1c181b6a2330b7436d511789c6147285bc3b90861411e163826720520cfc823504984ce0cfc8244841a16e210288ac0210251444e34b86d690d700ec8178fe1215916de301886b0b6d444605880110251443e232825a892f125c42350958c5a4252431c8cb10c542b62408699215944363fe846aa203120c88050a98d7a42a2885c07b1ffd442603e8ffe8937120424d510784ce0a9a882c1330111440e01681fb011544062d384b4a167099c85950ff8da643ea435c86b118221e2864c6bd219143f605d8620a1f701dc80050f98d3243de35b86daa1eb04fc04450f38d2e423a841cfe1211d228e45187b68b83420c3db45bd8b8216f2454c6290b31207646288a88d8b0b2440e86c4a1e30c4c34f84f921c143be3fa836ca1db0bfc1a7482391aa208c20850eb83f615ec2ee50c984ce0b1486450e98eba0f222cfc0410161166e2cd86070b3d42fe03390bea1cf1d742e650e58c560912821c425069d1fd682187f4a1c720e43e6c8c30f9942fe86190bf0d89438637186f8a1bf0e9c0da50dd817204c409450db866e04a286cc4830b62432c85fd0bf1095141628885050c4116f62de86209077231441d85cea1af01748614893918a224c33a48bb918622ea047c021020902360468001011d435624080310935434e3ec87e4a1a30c04218504da09a20ea867c2410371433601885ce8d8b099c36282a6a197099c36382a6a0ab099c0f990550119432619e82a4a18f0cdc09750c5808e3f9a861c4830d86169425a50c191321b6a3fdc8a30ff542fe44087f8a17b212c85bd0b70dad42ee34a86dca1731a1c38a50b79102228285ac845113142ce19f82a48b9f12043518577093517362e6860f0b9d42c62f390af8ac2172a856c5790935000e02c81c50006022a451c82b11461b622d8c6c30b6212d23dad08f00ba228404583cb9102)) (q (ReplayFast.packedGroup 6 0x122c33e8c3b052e14c417286db18322f6c450803100ba0f2c044930582623f7a981c237046a407461b8029008601345ed8c1d1f661b6c2be88a118a60f2c357930103f230cc1718294a60308dc119808d23fa04c40938c18a5ff122c61d853118324bf62a98fdea5f70704129479b8b4a1e6c86152f98da601f48e74295874a0a5297bc0d7047d4bd615492f387d20bc2978c1a707ea0882977c2ef04da009c1448690a5db1bec3808690a5d73f243c452e98c861d740f285caa5cf09c4137834ea5cb18ac05f80b90c42106c124517b835e45ea971c5470946136a0f1c1dd03c6009a1abc3ab06ad4b8617f8354a5bf12242468516a5bb119432181e504794b6e3198bbaa5b311940e8825aa5af190c0e9825ca5ab190c0e9823ca5a711940f0825aa5a34af442e864ea59f14fc31a92cda57a4b2e42e8650a593194c0a592c78f8a223a962c4b709a14b0e07b824aa583185c30885ca880b095c190d00b0c9d0c6e190840506354afe2f392a0a57b1104066823ea57718dc57152b985520d4a95bc2af07914ad6061810902bd40f639d878b207a4ac2959c63f0bd21992958c5590bae1602909d21325014abe0cf83b2a55b02a40b152ab8d0e1d321abc6af05350d4e1ab841f06a54aa60d090e4a51f113c94752a7a4661e5a952c55910294a8e15483c8a54306842cb529fa24a0d4294ec1d704454a6e3138fb6a53303c412252978f1a199a94ac27506314a4e17a835d10fd4a462b48174a4f349e4466528f833e090a946c6ab052d49060bb9240a517117c1f852218882488439d87e111a64a02944c6ab05294a1e9408fd904754a161548350a50703c47f752818dee1e2a93fc6af0ef549f605483ff05e549ee26e84fea4f321942c052778566422293ac7030dfa1a42939c09d02c549c63999126a4df0f444644ecb88ba3b2a936c43f0e761e1a925c45101de090c0c8819d012202a482f924aa4d7137440a526981d649a291ec5fd247949a606f8026a4cf0ddc1d852658c2214722aac55502c5498e7dc87869027204c4685261855e0f0a236c46d24bf3ee43c4525d8b32496e30b851c89f7485c27d523d8f1a48f292cc0f302c5495e0d38598872710fc1c98786a49f114492752558aca05d2929c2bf1e81219e08e834e9037219c40d8396a4a31f84433524f8c4e4842925c0ef04860ccc196819d24954936196924b8d560a62924c4450de21e22923c19f0761491613f83aea48715842e452418e660ec291fc0ef048511f63c7847ca47b1554335523b89ba14da91cc1a7076148de03a802688fb0ff423e523580d604ba919c8d110aa192a918c70501e60cca917c45d07ce11da916c6411f5d48ae22e83e708f1487e233921e9fbb06047dd43939fba0e4a914c425065d489e0d68474a44b117c23d522388be0d5290cd21909f9488621d80d7031608ea90ec5f32439487e08f88c4a43b188c333521b823e0d52100d20f0401486642987dca42f20ac46852158d5e0a52909c8cf10a613fa908c0ef0491483e3ec87d29f3311741ed8f98a41b0f9c23e520b809a0a4a904c74f078d481e154834ea40b0a541498677001e0ada901c627049146563529194a403082c84351ff80860a5a8fec0570272021a8c9c1f923261fb4046515f82da083c023915e9f4f01cc7d351fb828a02328fcc6c7054947de14d80fb036947d6017813f209e471a003c08b000e02328f9c6bd22ad47c604483cb1142423a8f7c02d22064134856512d8afa44b28f6c0310f6947ae45086daa3d31e9c412514580ea45128f3c6bd0db9479635e902ea3c7112c23b51e18d7a015c8efc7af23bb3eb488351db805a45f28ecc5bb2001446e352911aa3af190c7d251d5809205728e9c1610205474641083d8a19f011c86751cf8d6201448b751cd9f7e0ada8e5c04d0d5e0eac14c51c9805647028e3c69b232947163588051095504b605d812ca38744dc04651c1a26e02228dfc6bb005e46f634d91b0860b0c1421851bb8062022a89bc3cb226d46e634d86b7203246528dbc69b21ed228e45191058056015c88251b582da0e8c0db51b380561adc0a091b1914602228d7c3cb114240a28d6c1ff011946ae34c849b093215648d4c4ff10a620928d3c30f06d942ce36090b2a34b0e8c14c51a38d4a12628d0c4e10ddd467e1bb83c6a2e715e48b9519d8112466e82982a4a3331b4c15b5177874245da7f1cfe30931465e03581510172454a8cac035061e40e28c9c03b071209ea8c8c063220d463e4328826a31b1abc14c518ba02a1b7a8c4c37708c60f1a825c36d20961b7a8c3c6050b95461633b8296a30711347e5518181e6146a8bfc1cd02e945f62bc849aa2f71d242cd517985a645ca8bbc327052545d635e9158a2e71a9481c8feb093545c680c8008a2df0adc14c8fbf052d45b63588298a2d7107c19951698d620a5a8b3cfff0b4e1e6e3cd8848892f059c0598033092d459603682110161125e24184971ffd458e0218292a2c31a6c80c515f8b1a06da8aec19f22b7113c3168474a2b300f434d86db11363fdc8098499207213a418390aaa2af1a6c36e511b807a126c13d856d22353f3e35e8fce8a431af416682a48a37146c3048520a2ab3eb486551538d8e019c7d690db054945463828720a28b0d3445f51359fa63c92897c465078d440644d8ff70a7a40d2823c6992289) (q (ReplayFast.packedGroup 6 0x13e45b0490186262fdc09f89011a9e0adc3698dad1b72017434a82df236626cc2a98db092030cfc1628af88feb01340218237046a407401482b912020c4c4828bf7195204fc4838d4f067e1b0402d836d0fea0a92483c2b9046e08d480e82e31b2636e40fc86b7111a1704003490589f21a7c481d0f1115a063424c4901857201340218237046a407461b8bdb183a1a7c35f8c2b188e1adc98146bf846e08cc19f86c100b60a943fb8ff723b6310c0978c190a6214ac61d84c3187d0fbe20c842b0666187c11a860d046e0fbc481826d04ea407442f8907004e147c48086bf06264c3c9868c468d7f122c306861f0a3e10ac11884211896386c6de8ddb0d7e0d446b1833f128e035c48246bf8d7e00dc15c82e5180e382c09f805d2635240668d841908560ccc306861f046e08d4481901d0a3e09b4013890704ea0fbc210930f06a22402481c3ef083210ac1998235084208dc48a89391b0e24f449b835104de009c4818c8925fe311a644c48909f2340a481cd870462240c6258d3f019e035498b49379b0e08d411b8233126e46744808e1b1a7e0cfc1a080351ac632241378125004e04c498b4901926e08dc119812f046a08dc5f7826f004e1224480519d926e08dc1198c4f068204bc60c4d879b0e4c246254939922a0fbc20c842b0666187c11a84210c1a08dc28f8489004e09bc1a8893f17de24dc6c389391895361e18783131a7d2fbe5f78341067a359a5f7c61f0c2a183430d8c69067e323249fc237046604ba48ac3ef083210ac199861f046a108430682370466361c6178d8b1a5e24fc18a851f0912009c13783511a9224dc1a1812f18dd0fbe20c842b0666187c11a860d046e08cc1f78d87185e241c6978315127e147c244802704de24546a48bef057247ac13c8d770fd61b1c0338fad054a0cdc097811518dd2fbe1378d49123e0b046c1493f9a5e0c5411a8237127a13dc27c8d7b1ae61224013826f1a92132c5f782ef057e247a483cc2f1b0e106421583330c3e08d4118860d046e09b480e885f004e147c6b982b9091613e434f80371aee24fc48380cd11d21264056884317de1edc98a493998563064613833d062224da42fc235046e217a48bcc2b058e311a1f7c939083210ac1999313046a08dc1f783110626309c136901d004e122c33e8c3b052e0ae448b8c3f0a5230647ef893b815a135248bc313091630ec11b82350622309c80e8c370c1a187c28f8c2b0856108448b834f18320cf437b8946922f019c363912917b600c4347c237046604bc7ef833702624672342d05301110fbe49c841908560ccc989861f046a183411b86850a3e1a3c49e92ef07de44a415c932310bf0a5c136867d004d0fbe20c842b06664c4c49c86850c1a187c28f868f127a4bbc29c81090e1608d4210823704661a2c992826d004e19f448b8921053618f426e83ef0a6e24ec42f84590fd2095a992c235046e4c9401382ef12414c96177891ea6431164237493d846a08dc49e893f004d4bbe97784f709e630da977cc3f09f236c2345d1290d151a3e2158235084208dc119834f126e240401389150d1e24f2480c233127e245c347c11518ea13e460c468b846a08c411b868f004e24fc4818921015a1a2c471468f8462240449e868f123d1a1620c842b06664c4c30f82350462183411b8489203a009c48093210a3a24f498f891f0d0a1a3e05688df0d1714f40678c3e8d0b247c34586850d1e08d411b92eea6474c8c15d82d117d54c8e69682c517d14c8626582ef123e4c7e98f82d3058e34b298fcd3d0576357a894c1551fbd24e620c842b06664c4c11a82371896358c49c802704da34fc18782bb123e44a46de826d1896106421583330c3e183498f893d0a3a132c177531f8462240434586850d1e08d411b80cf11be02b497751eb89820bba894c41908560ccc6b1826d1a7e0aec625830f123e08c4480861f0c1a124428f893d019e237c05682ee9273106421583332626358c625870b046e08cc244848b1b7a376c01b86c700ce24e469f830f0d4a0aec81c91290fd524e633e82971272382a894cfad22520a948638c8892730ae46b1848b1bb6019c36384891b7a00dc21582270462108434c91eb031a212c24d84991e4a12d427785590c72204442d853702120cf41a7890501ae24e28f5c6c723d54c660aa8124a627187c11a860d046e09bc0138489091619f428f9313189636f46ed8037263234fc14b82b905ca301c705813f263b017435d931b8d3246c298cc4891b7a00dc118830f127e240c06793179c16238c2458ddb05a6002449087f1015a0f2c603931580ba0222989c60d0c3e122428f848b261e0c44350893f262a30dc61d803d2626311a98ac489006a13e46dc8311091612246d686a126271aec988c2d322e14c3e33e848b091208c49878313127e240c27c84f7019e36c42a988e2a61f08d41188c371876309c34f829705720b8c1728c3317b6311c018805d0d761b6c44d88a11fee0f2c24d808b0ada07ac0fc81b318394bfe627872125fe4c366278c4b0d2a10642158333185e08d4210823718560d4419f89370622309c1368027091630ec985c067112924de11a8237127224dc01352ff846a08dc13792ff004d4c261888c26a60f09bc11a8237260e0ae416f8bdb0086009c33e8296a60f08dc11a901d186e1adc1379303004e) (ReplayFast.packedGroup 6 0x2240ff81f500b634cc66483bd1a59238616f918b238d0e9e1d38cf8915b017425a43a791c20b7c89b88e105be22b489d82df00621a6488e849b0b9e15b467e83a7027e001c04481eb120a016c1188d6b21be3272482c905074f08c460e8c53074e06d40f5820d0116016461049058462001c0f581f5120a0ef40da83a719d524161de8c9491c322b434c8bdb17e600dc47082b905a60b1c5f48beb120a44742e78bdf2396303a482c3bf18261ae442048e191c21ae435e8c13077e2faa470c0370d3208d411886dd10d6226c5ef8ff72026126c2e791950ada303c5f483a7009a06e2456c699046a08c416e88e10dba21ac44d88a11fee404c1e588ad17b62f7c01b91950936173c5f4856d181e01341d581b891c30b7489c86bd0d760b7411a82371fee404c88e86df11420f2c4568bdb17f62fac5ef919504de2fa4026848b004d22b601881ff000e4c02451c6e920ad203e1608d2e901b08d4118860d0c3606cc8a181b0901308d411985bb03d11f2634c869b1ae6014469747bb8d721b723dcc2c903fe022a213c4271aed1ece33f87088d7f35dc2938d7a884f35ec2948c6e87df203413c40b5816a33e213ec4910d7e09f424c40d9828613d44e340b5816a346a043c05903da021a05ac3ef083210ac199861f0c1a186c06c87b3062602d421380450082147c2cb80a10f7624e43dc8db125de050c4e347b9898a36e43dc8dac8f770c4c27c8b5b138e1eec09a814318ba44a465847bb8af2344a3dcc6a105a61aec3e4442781b22f9205ac41908560ccc1f780b501b22f943d980451a06183430f80450a3e010418984f9084e133c65881430142271a213c4cf084e027c4e381431a19109e02280430082109c1188a7915fe4c7c8a287b9144206040c18b490e922d6a3dcc09d2056271a213c23114f2106430684270c360ed42ce8b4903162d6a3d9c02917b601140218041186e361c6138c1d188e0b4c00487f1031a453c8568c3f099e310a06ccc25016a0fbc014841908560ccc09f87b30f76017406c8265190a24fc1a68d5f058a1b1c347426580ba1a5416f91f081b30174241813f062600a40598809101e36e4028804f1a7a32e413282d104f21fac3f787f10f221ee41e580d902f2021a407c13f01b5202634a82df0d76228a3ddc0290f7604fc1898dd705be22b43d887f710120db419b880f009e32b449f8c791f1a47f46a981ed03f23364457c3bd1b2d203e30f860d0a3e203c6d648ad8d2a187c11a86150c1a186c11b8ff7202609e469c901d1b5a207627c84988f7704fc30f860d097a147c3dd92fd062631d4407c4f90aa6271a3ddc13f01b636e416f913722091ece09f831300fe0fbc014841908560ccc30f860d0a3a1eec27b92ef1bd6014416f8ecd04ca471c3f587ef0fe2202c1e5836d066e24fc0ae8c7d00ae1ecc8fe47bb8c3e183428e813f062601fc20c842b06661eea406c7f10796001a3ddc163138d1ece0148231138e264c47084f725de0324027879102f232c235fc23114f2183430d818b03022d6c51085f70b2d127624c904d01110dbe11b8233069a04ba06dc4f91e4502d63d980b505be345a05ac7b307de203405a8491120a24e205ac80d17b60c4c20c842b06660fbc21086bf06aa347c014861f044e08c430682370466147c5fb869f21e213e445688af14f22b043dd818d101e12740938109066e04c406d836f016a116421b863d04ae1f943ec88110ae63eea406c3ef014208dc119842b08421afc09383548f6710ac21086bf06aa0cdc1f78419066608dc11987b3126e00a4406881d17b601140218c371b0e309c34f836d20722cf68098808903b0c4c1b68809103a404c8788279127324e4028804517d124e65fb80431a69203630f860d189e302c18980450a3e370427c8aff013e271a3d9c42b08421afc1a8833707de00a43d98d87101a1a8481c87ef10160db42158421260a0d523d9c42b08421afc1a8835507de1064199823704661ecc49bc131024d1ece0268337005224dc3d98938927b33541de8d928f6708dc11a901d01121ecc405836d062630dc34f9307188d24e619b8c4f0626412c7074937846e08d480e8937011a1ec43d98ff7101601741b68313186e307461d869f23b6126462184c325dd24de02c805d046e08d480e823303d624dc49c81e9127a0ef465681f91b2d24f602c8939077a24f42dd81f903fe32d249cc6e3184224e466a493d8dc630cc6c98939862613e47fa493780b232fc67381f9077a368a406c0291b0e309c6a1813f06da2024406881d079643c469a804f1936001c3fac1f903da34cc1de8cc88d7f1afc3fa8cf0922b18dc20249018b8202223fac7f512020b44482c2d31805240648086bf1a3e361c13c87ef1016241411b8233025e318a480c7f507de1afc68f8d8712022f6a483c05b2165240661386a100520b4481c9013113643dc62347f5984a183430f83ef008a147c20c842b06661afc68f86e31b0e08dc11987f512021a8413c87ef1156202c87886f925de241498c8c74920b0d0409a836c9203011411b82331a6a13e459e8aff0682027c0928c668feb01143fa89051a691fd602282d316c213e46dc46bf9a3e183430f8237046a407428f83ef009a010c20c842b06661fd44808c3717b6307434f86bf18560adc35a8c4705be4c0a35fc2c50d7d24061898901120b)))) (q (q (ReplayFast.packedGroup 6 0x9f4334861f0c1a0e9c13789470a3230940a1842b046a106411b848b004e010c19689371e4a210c3d088e119e124de02182311a7e255a13ec6690c3e18341d3826f128e146406c914519f230942158235083208dc6dc84f5006e24dc2458027008601041968d3d19720c3c352827c926f3214173c5291bad03661d3866904de251c11a823101b20ae417382e5126e309c6238c4f186e30cc01e869b21f2226c7fb9013093609ec818856d0706307402081b8926f33e41d3866904de251c06c82b905ca24dc6078bfb1ac6339a5fdc61f19f20e9c334860d04de251c28c80d9083210ac172832d057224dc60780b517f634ca607c26f046a08dc59ec48b014e009a49bcc3f1b6237bc6f58ecd232a1adc34c901881b334341d3866904de08d411b80d90086009c2458c0e81b333e41d38669194a187c306826f128e146405a842b08320cb469980411b0e466419b8d93028603646dc8d351a7e24dc59e88e09b27364c61b4d878c3e183428c8bfa9a7f36e41698d3497f72fec5f980d9814203625f9cbf31b5934ce11a8237004e19f43448708994b0c1c42f8ca51a7d217e021885e994b09bc4a38ca5046a185430d82371b0e339c24586d3004e01046c9830f1a7a350c35b913505ba34cc1de83bf2002131c2e54d93984e311c6278c1d05a61adc7d98579098e310a6c3c4ad17f6358e18785271a8534fe61f830f1d9932966528c3699d70fb40ec875d078d303e6868d090a4e347a603c1852079248667882cf19f9245e48b8c248cd319a41d3892109823422490ccf9074e3434607841908560cb4334861f0c1a146460389211849339e30f86150c1a186c61d830f1a713376642833d1abd3356696833d18cd304e696931f1f1a34f24a3c235046e122402280268cd319a4686868b8a52318a334c669083210ac607832d1a1a0e9c67c861f0c1a1a2c4a3851912434c7c0a182311242255e05380a1132226e406b89b292434c7c0a18235046e24824a3d31f028608d411b80451243009c678830f124202b446f4917861e33c2345cc2b184e311c15d86c700ce08dc11991f311323eb486382a48cd310646078d0d19f202d430a84210c1a12243458c371856309c48b80670d8e00f42938c4f0e2e311c817889b11323fdc8098fad206a0024152835b0a7611ec33489568d17251c20c842b181e0cb430f860d0912146400b8d0d074e33e411b8233263e049c3458c13194b0c3c69a4c1389ea02b449449478856303c30f860d091214646868cf908420d3c6098947263e32946af8d4f196b1aec89a4ca58d8e0cf463a8c8519130b1c89a4947928e13d4625c52918e9304e2948c18981f343411b8235203a187c3068519074e33e46128237046a09b40218027203a340c0a184f511d202b44948c0b99e60b1c68b4c0789163422490c235046e247c490802698071c5c6fb4bfb9876149c6274bf79b8231d48a28d4e97e7149c6e04beb996a07fc6524bdb8112414c8594937a34e34d21d3c3a71a2d2416168919486af01341ab49019c0243e46da47ef80ae130c64043a799f22f9416f83a7016a08dc1198901126e2f6c01587ef120a2fac35d805d13263b3429385291a86319c347812f069a34b25f5c2df0c3e1854306861b1a7247d48dc805b00ae01646ef8d5318f233645f4d145077a0bca5efcdad132634d2482c235046e407426a47ef97ca02d467c83a712022f6c11a82370fde241469d901d09b5241616f91f52372016c02b8e011ab60dbc64047ef816a33e41d38be512022f6c49b87ef19e2240405a8cf917ca0e9c5ed8bdf126e1fbc24582df046a08dc136901d004e01344828dc1195240a4015889b11423fdc1e58007010e07ac4048be8920b122c01582df120a226c4508ff707962fac7928007010e07ac4048cdc920b43e481786b50d7224147124bdf926e0b7c89b8bde97d708d411b826d203a009c0268cb11e4a32a25f4c235046e332466e901d1e4a33525efc02b000e441404481eb00b601644048ccb06de317a3f7c02b05be0c3c8e391f50fde1fc402b805910160f2c1b68007066e07ac404893f18bd2f6e49b82df18862f6c5ef8c27005e2fa41e588a105be1b7a5f4d301011207ac02c8be897bf0b7c5ed848b046a08dc13686ab203a009c61b8029009a30745ef9301010e07ac5f4c80918412f7e3d883cb1fee228489690f9205e314c62786b90d7a1ba462b8c2b0e56415a5edc235046e30ec5ed86bb00ba407461b8031263524de0a2813f187d24065f28cf9126e240409f8c24920302d438c8cf905be187c30a860d0c3624045ed8bdf1a7246e46ef4bdf80560b7c02e8993011246bc6a14bdb984e30ec4c9c05d237d240605a871919f20b7c11a8237203a264c61b8c4f187600c487c805d1201264e11b8235203a0b7c5ed8dc11bbe1aec4c94bdb846e08d480e82df0d6e340c4c9c02b205e22841e58939811201746844937874e130c68949058b724002470c2d3238d0e9e67c8235046e0e9c4708bdb17ee40745f482d3238e404c44d8237046a40745f482d30dbd238667c82df11c230dc36f813f00560b7c45083cb000e02240ff81f500b6364c66a83bd1a9d238667c82df046a08c411b901d11c2309c34d802f0dbe226c4509013079609ec980838303d607d40fd8c21183a013c84c48e191c204fc11b8235203a0b7c89b802b000e) (ReplayFast.packedGroup 6 0x74215842106a21d946bb8d8b0a6221ec63748df806200bc6b98d2f1167144c195810490f708cc35f815302551d963b2801d1a3e016c05a8d1b046208dc8598895074e1fe434c83070796022401481050a1a144c5f98db08ecb007405a8d1b046208dc6a98d67132634b41958049020a14342938d56803b02d406c827d00aa2484525807500e6007443d87651856354c6658d6700561aec29380891aae1ebc1e5884511423ffc61284c91ab51d9605a80d9149601d400e892110f601cc02a827d0d7a237c0158c2f1876308461f8c4f261622cc34b8c330eca314a46fc0d900aa02d435e827d23be022243dc0d900aa09f46c18c471abe383c0158bda803b346c37480d9149601cc03a892100aa09f438c887b003a245c19b80b504fa036402a8921149601d40398c1911be311c6158c3f0d7614843958fad18a6226489848df81b2015413e80b5005602243d78fad01b2292c03a80551a2e1484679401d81b2248400e801f00fe346c34886a909a921ee05a86c910f6375c61d8d5311be336243dc0b5187e00ac8e08d5f19c221ec70a4c3f984230ac43d8c56922f292c68d871900fe08cc48b4c199bae472461d4a4b9242292c6eb8c79016a30ec88283cb114202d436f4a4b9496346c652802b183214c42948c4f0e3230fa652c0d900aa09f405a91c0990b13a481a4a4b990a292c68d4c3785660d3a46cc7191a351f2e46c87ca984b357c6b390f91a9d248606c827d124201dc03e8055016a30946238c851abe337461b4c2580ee01ec03e8055016a30946348c5f1832237e01588df0111309603e80b5184a1ebc7d68f8d19e530968828c249243036403b807d00f602d46a48c6f1b0630bc667910511bf1ebc7d690a485a3355c19e8c7c816b346c15c80b511be0b4421380d900fa0ae405a82d1084e036446f807512420b7c6428dd7149714c42948e0f0e3237aa490c0b511be0ae4168842701b201d46bb8c6f0a6214a46c588e98e3235ea168c2d11b060b6469742d185be0b4469e40b5816a2f92213c049084d217e35484891a7609bc30f82350c2a183430d8237009e303c0138d3900f21aec66481f50b4e3ffc4248ff1203612ac28484d8901f076410f480d841602c2213c6ab06560a5a05ac80d19e601bc05a82b919f203642138920901b02d467e82c319f102d61f680b48ccb143483345d182a2036224bc231046e0364833870501f902d605a849700de01b46658ccf058e338224bc0b505720364213880d077a332466782d319c1109e195885e85cf17ec33240b5816a0946007803f01b102d624b880f092e094415c80b1016a054440681bd046a185430d823704de0efc013848b0ba239fc21382d305cd203e037880da63e360c4078d48892f0ae435582970656125a128c25102ae125e06c806f11d1094626581bd05721854306861b0162133c262805500d601bc2e4880d0b2e292c65286ab052e0cac24b8db91972375c1288dfa892f099c35e82c718de30bc6bf8d77092e3282652c61b0c1a165c30a81bd0b9232946738d1304a234ec1608dfa9a27375c1608d3699cf34d41608db8994b32e41608c9a9497186c30685970c2a06f42e48d5b1aa6353c64e82518b4e15e40f88a4a849f093c1289050993307ec3da4c37a20a414c1504c278096142c8334c1d88561064118823701fe040c024832e981f08d411b826f00fa009a605c6a5007a413c81c4c0385c207cc0464bfb8bea136215fc2bf0d7a46f249fc077127d21864308498967b1a5416686da92af4c6c6d84947888a1e22493cee5123f3e7c237491782c604aa489c07d233123fe400883091fb0efc2e542e7990a0b9c6f548e9981633e246fc8df1a920b7c6af48df858a0b346c148d98e2e34a23e5c2331346187c21586150842183430d8355136a04546378c7d191a2fbc293807d18f119a62e0888c874f0cfc87790b2831f1f2c0c7427d81b233e46128135027e318c0358be481b303641d380b519f2309409a827c81b30e9c05a84cb01b202b40538cf9085608d420c82370cd2009c136832d122e237a334c0b5074e131426580d9015a0ae467c842b083208c446c8c251a06345c684869911d20cb433480d711c523a615c82e519e6236e03382a68cd333c44ab8d0284fb44a463140d9816a0e9c67c842b08320364136826f065a4c7c48f827d061e44a41378c2b08424b9c60c833d124509f611888fd04da309c06b80cd124e152446d40d9874e036402080291a2e02d467c827d184a340c64c88e10fe2063485684cf1a2509f60218cf081b3345c1d38cf9046a08dc01380d905ba0b4c33480b10cfa09f2334c553016909f66788cfd07be0a6206cc0b501b2154c46e40d9816a0e9c1198913046223fc2a389292252033c0868c18816b09f406c8c03016909f61d3866904de251c67c8235046e309413e82b905ca2cf44748db91a7a2fde27a8957806e0c3c3528937a0723fac24c48e98c3e1854306861b11d23c9489a88430d761e844708d3891d336b469a86bb053b4584470427d92ae19a406c870b074e09bc4a3829d04fa36b42948bf684fb08dc11a866904de09f40138cf901b2451461281430c3e18341d389470a3213d40af88e884fb255c67c827d0cd2187c30683a704de251c28c80d9228a30940a1842b0832010c19689371e4a210c3d088e118ce14a469b495799f2)) (q (ReplayFast.packedGroup 6 0x24042618dee8c3f122c607804700921a643d0807d0112023402b81fb057e0dbc1c7d0f9044d0afe02b87ef18f9089e30f86150c1a186c646887b1bdd0056092801d016a1afc113800f0096011c0248015057e0e3c1b7872b0d321b7c3d0c00f113622847fb90130796126c044808d00b207ac3b28c95077a20245f547658f421fd2395cd3519521a6c6e086b70db6226c4509013079640c4043893c871f003c02582bf0092011c24580b51a361d9469a8ca918ea1a6c02b80890f620f2c80988a104f61b6c1c786b90d6e37146e4872b1b811d9600782bf0092011c29c848b00fe02d468d82310f9240d4274816102060c1c3f587b10796404c450800921f240bc64d86b9225a1d923f5c08900ae318a3e4c8431fee1edc44d8089205e015c02c86b918be0f0464847a1830a09ea3b2cd431a8e3514395c6e90e561a9c82b42bf846604c40a2813b20c231ba00ac227001e005409881450276403a00ac01d044e011c00786bf024a02d400a8089011a016c02c81eb193a332c40481fb1ab5005600e82270092011c02580150d7e049405a83cb11421d943d0805b057d1e861e588a10f623fdc24580b51a36353c6128c9d0dd21b2c896902f1ad61ae43538d6f0e561a423b2cd3523ca34b2113c6bf024a122c00e80b51a3608d411b8c0f044e13a428987a10eca1f2404487b10f5e3fdc7d687eb206a34d46a7826d10fa009c03b89168f9308d411b805500b6009c1368d2c8ecb007435f82270f4204942458c0f016a1f243b247a19a3608c411b8131028a03f43d08feb0fd51f2668d851309d202d43d883cb1fee228481a91f31a9d089e092848b181e1afc00e80b5046208dc0829067060e04c411380090fe20f2c3b2c08900b633ca113d0670262346c11b8231020a0cac2458c0f016a34bc696805b0d7a02243d783cb1f5a228443e8521205e089a35fc1250916007403f80b51a3608c411b8029006200bc0168765181e05140c68513020a0c1c1958d2d1e76412c113c917066e24fa0c6cd3519521aac213832b05360e8c1784125803a01fc68d86bf031a04940148031005e00b445982270a721f242898d028f9308c411b8105065634d464d86a90956162c26c422780fe02d468d8231046e2f6c60c810506563b3469a8c9b0d5212ac264859310be3514609904521e5049605a8d1b046208dc09287c90fda04c407f866501fa237c183832b1086089c76647ed8f92049405a8d1b0fda017404487b11fee22bc46fc4e9206a2f6a457c0b500ba02243d890131a3608c411b8105060e0cac00487191d991fb605a8d1b046208dc6e7850d0cca054c0828c79060e0cac02b8d3701121fb400447c9824a02d40a287c90f6224e23e4c145016a346c30f82310c2a183430d82371fee404c4578d03206a13a40828307065600243e48d38915f051429c807f016a346c30f82310c2a183430d82370d52144c255810509b21624183832b001234e46a2805d0d761a5c8d841259a3602d4007804b008e012446f88af09d203b40928ff7206a36b45ed8d35028a264a46fc049008e003c05a830701d60494809800919e10496092823504661ec44238089011604e40f58d090d7612d42d08fdf03d231740f68c5e824b08dc119805d00b6015c6a98c79069a0492457c049008e012c05a8231020604c446f87b10112017402d80591b5a32b469b8d5319b21a648c988ae91bf02d45ef8ff7016a1a643e48cad1a6e464c896911d1b2e378c3b88dd28f9302d498e418d816a346c11882371aee01740c6876501121ec41e58ff7202622843d087eb020a1f2484747eb89d2144c81a8d728f4302d468d8307065600246974765846208dc46f418d80ba346c118823702620634014803101fe144c6b9418d826202d468d8231046e063407f80fd09d2144c183832b1ae640d46978843044f1e84004418d82621aec06180b5044e08c402580490f9235cc697876502060c1c00487eb0fe221140c684b50932137431c853d23551d960258d730d7602d468d850d1af6440481746bf803a346c3b28131124235dc6c5805d0d7e00a452546bf9b16199435f4a4b8d76030c05a8d1b044e08c402580491ae634bc2938d7b0a1a040c18380090fd61fc4422818d149524860988d1b0c3e1854306861b027205144908c21191a37bc332800f1fbd308635d80b51a3608c46108bdb20ce040c014804b00920c1c69a869b22e1308635d805d018602d4113803121f2226c44c8ff7108a292e25a852f0a5a46aa490c0b51a3608c46ef8dcf0a1a19946138103005201246d683071a6e43e480a80088ecb007405a82310eca09bc52589211bbe1adc61090f90d32226c4508ff70796126c044808d0ada01640f58cd9077a365c0fc90c51959308605a8d1b046a08dc6d684890096009c45980552379248605a8d1b046208dc02e80890f620f2c80988a1184230ac45e8dc11242144c0048307020930ae35d80b5009640bc6e04c21816a346c298852721f2264c60c804b00922f7a60ccbdb046208dc48b80ff020a054c5f9c32b1d992f6e28685131b61292e13780b51a3608d41188237005200c40178921116614c448b8075004e12245ef832b020a14342938db09167187c11886150c1a186c11b8d39116636b2490c231046e37044598d42922f08c411b8c751166319a46fc02911bd21ee0a98fde8ecb) (q (ReplayFast.packedGroup 6 0xbe47cb46b389421aca64ac49f0b3532461eb847298fb11344bd897706ee237c63e8783105e3efc3ea8b908dd710e44bd89770e8e1d0463a88d111a63e3c41a87d508e22e4422a845915ee08cc1bb8c8d0f061bac7df843116da113c95e8aaa991b1a4446f82b50789320639a889298fb30bc49b8aaa98eb1ccc3c348df8eae31d2415cc25083a237a18ec0d10639200e415880298f30ddc897471f92f625dc62f871e98eb1d6c3484c6f889e11d2634c0af0d1d319e226828d18c70be41974c5f8e221c4c3484c5d8eba1df262bc04723ed314e46c924a967b1af459e47b984624b921f7c05b0f7100d601a83ee989f0b4c8fa4c4b807a45e2623c0112129202631988088c2b01f430a4c438d6e451a3ddc6970f75301e21f8c06987f158495f4c3b8a7649ea619c63b25f5021e016808681b704d406d4c2f889e491a615c43d1fb9001e0158006984f0b2c8f24c25889a49124c9c2d91325308601d917c8f5b09ac3d6416b845a05aa3ccc26b0f310dd6135837485ef09a417b4c1988824bda609c445047d303e01e91a29817019c8fc42958d5e0a525f9c03b22592fbe036920097d7110c9404be588a248425efc62b244d2f6e024917694970b1c7c645b180ca16c241bc231106d09861198260937b112c123468b8d561a2a152c6ad0549265e2458c0e930b01448b4495780a2423249fc46125a924f623a82490172402249cc1ab049524de22287d91f423eec9209126924b060c491c4451f7524861549088922f145c28d8617018616740bb823a92031d5c3ad92ec8cc718942a5866291d310d41b4846a91bf22cc348878106f63ef246cc0ef251d22ce15687131fb522be319864e90fb31146218620831f02cc019818e90f718ec0e0825490bf176432948098baa3f0a3fac463240d180e26e86028fdf1d2492b47ed83a211941e147eb86a20d5405c92368f97113491483ae8f9311341fb827f245249123d0c41f08261c1419947658c5a0922395c0cf047d1c3e077845104fe0fdc7e382f3084a024c04f83ad032e417a347c27f05e51a2e024832b05351a16281850f0c41187e01886990f6a1aec34c908f0062226c44c8ff7108a126c2eb88ac8c371b8c38746158da6400432185d188ca08f2120c02f0d361ed2047c0470482023c867452180b614822e4c6991082433224bc6ab06520a5a15fcff72026446a152c04f1d9d007611a8237003909462f5877c844f127c26d418d8ff60a9200ac01517ca0634113806b0ba1089e0c68251016a346c04a80d90c3e094411a8237015a089c013848b0d1d089e210826f25ce248c6798c63067a33e20c6cd1b04a2125c12882bf016a346c30a861b00e201bc04d809900d601b42e4868504fa089c833868b0a26063473f4685884210ac1a78233136a26044d189bd0382333c665833d18bd063611b823101fa0c1c83384e9016a06341b7c6a506dd0afe34284c7057d1a2e1188237065603f20c6c18d1b590dbe01e8936857f005415f8be485a31aa402585130bea12aa15fc72b016a346c26684cf06de00fc16882bf1bae35dc6a98dad02a23f3c63c436f816a346c06c827d012a026c03587ca85a302d468d842b084200fc15f80ad02a202541a7836f0d160b446bd472b9a361a1403784cf01b200fc15f85d10d1f34343458d088d0b00545f246659136404c286461f82ae1992286c03d0d4a40e21b7c235046e248c4928026857f08c411b80fd0e0a03fa113c1310cca09f20c6cc4b1b61049609289850306265a092c18b030a25f202ac8430f6e023200ec26d0092009a00acd17003a01fc68d8231046e0494245801500aa00a4018802f005a303c5ed818d020a12f45f94055802a049400e8d1b044e015415f868f1a36122c607804b0e3236c215fc01d024a00541138055091602d415f8c0f0096011c0248d730e5604c409c8fdf18e90afe00e8125002a089c02a80b5046a08dc15f901d097a3b346f78d7b1aae1a6c1c742bf9a9e0dbc02d8d7318ea04e40448d7317de187a02acd1b17b602d4007805500fa01dc8338685026212f40448d4f23c231d2113c015024a007405a8d1b046208dc24882bf044e003c02a80770d0a143438c8665020a04c4183832b0112302c6978cd50c3d1a166bd86851aad089e15f80151a36089c347c7191aae016c3b280b50d7a2364347868598fa04e4342887c8ecb23a468d4227857e1a642488015024a122c00e80b5044e35246bd805b0eca011c65091ef098635fa3b2cd1b0a1a02d411a8231046e19940138105026209b41838c0b1a5d089e1b78bef044e015c30f86bf8272022230fc7af07963eb445085211849089e6348227071f016c44a436f82123f7c113813102a61adc6ab805b12ad0afe00a81250916007403e8c0f008e187c0988cf902720afc7ef8c5c857f0dbc098848b181e012403e8699016a04e4113838f0d6e226c4508fb320260f2c2bc876501163f7c15f436f8916303c024804700fa0dbc35f87a11af604e463e47a1826202d468d82310a1a130c08183070f42015c09c91ef1afd1e86633917319011afe650813918b9187e00e81250916303c02480470d32005405a8d1b0f42187c65890f90e3232fa30fc0b5024a122c607801d008e012434c87a100fa005403f8d1b0462187c3d88ff72026237c88e86bf06de23647668009060e474a35fc49121f2) (ReplayFast.packedGroup 6 0x1bdc18d51a786c60d745ab51a385ea0c5a7d1c5e51f4546763148516a3331f6c041820287e311841f84f4185ae3d0286fc37722463be686f83c69daf1864305859685930b247218ed7059a3be28cac53d2129464e3fe846ea12b043c0a54f31a41e082278fd0f1007e4252728ce511e62494c72b4e519ca20b3416c8f1ea31710dc8bec1831f7545e6035806f069d45de0ea9276a2e710941cf832e99bb3374591836116f5394672782c11ca145c60c192b0a2d312ac8e2804b06594146226828b20a1458600b8025036511e62308478a287184407180c0a25f11143954d3f8ace1d543a08d3ea25b17bc2e6512984420eac3bd4e0b888a382a891c3770785431606190c4a23f11340d480f50485444605890f10082090a1a1ced51d060d0c7775105a0f2096a878c03f016143be83b8bf505ba301283bcbf11ae20b846c2502da05a41dc19950df8da201d415b42c9a1be0b2c1648e48a1bf3b641708e3e840311141008fba873b0e7421850cf80d64442863c177044143167c78c12a15b113414581a90759429615a835088ef118423b5095803203fa846c041076542260f09260a0cf15ec3c35053892215fa7dec4671f79319e3818c66a0a303d41964fc38bae3f0a827c75d03ca0f1a656c62b1959411627b8788a0330ddc1468fbf0f02406281ec62924b940c61f0902b889a0ddc49b501b88721e1a80cc3771f7e118c3c18c8ca02b1d240d383b2a01f09fc1984ff58bfe1dfa7f5c7490f913f7e38283309fbb434c3954fcd850a0eb27dac4370e553e36035807304393cee15483c49e5b075c25c85cc9e4720b47ce8cca9d9f11646654e258c0e185c28f4e1b8bfe088269dc82f08e109ce1398d3a9c2b1134233928f1f6a038c07a86050c1609846de80269c1f3f646094e0b9f421f64609878901861bc48c14e018c0a49926fdd26308e137de3ae85ef0ef937be3c182fd08610a36226828d1bd71d1c1d74de38e161c826efc7930299376e0e791229a6f03ec69b4dd79aee3eea6e9c1c924a90ab609882ac9b9f09fc1764dc98bce15848504dc588b6095a6e0cfa10f1136f611a83791f79362e2228d8b1f7535160918d449b730a2c0d183b29b631e5c6d6d2171935368e0d492c29b2f09d41d646eb8216116c3754d9382563a0a6c5cfd9224d361e2a391509b07128428d4ce79f4a02e46734d7f8c5e18826bdc1970352009a6bbc7fd08e135ce3148cce9adf3e7c2384d6b893e146a6b3cf9f04ad326e37b8c9a9ac715f47d94d5f88ae11645674d5b89c6339a6abc7d5105a354e7ce8ee49a9f030c6094d4989423352696c425082e10ac6964d47884a105c1d74d458242009a6a1c193004d34fe1bd87309a7b17fc3bd4d3b86f2009a63ac629093e31d42ca4d3988864af47ec87889a6f18b41254d35834e32fa699ccd5001e011480084d89a5f0dac1b48b028f271e4c4194d1788ea345c1244d2d9f9a3cb42184d1f86c60da45a14d1b8092422a68bc0470201344e1248475008e41d2684c7fd08e521fe1b4887e99fb05047344cf986f610c2679c48909161342678c28d0661339e11e8fa500e604a2670c04b095533761b58363162133663548cd589b6447c2684ccf893e145a665c10d0c7a095a664c28b066132fe24f8cb98bee166a1ccc399086132b60d6824a9953113431680fb04960e8c1984ca186c61f5249ec62b1279327615480af05e1326e0688c958a7a49ea18ec6f7063931f617e91a092ef17d464a47ff906a11ba38fd12702ee1ccc2cd46fd8bee4a82375c63b04ad1ace22c82568c1b114407d8332855b1ffc1f0860d0c162ef421c86b30de21e2446788d111a620047c78835055a1bac59c86fd0faa11c45c88409195a2db4154831904ea0bb2359c7ff07c22ef421c897b12ee326c38f8ca116da21fc5e2862d0a8e2aac95e80cd1f221f743ec8b91100220bc239847108120c5c13a86b306ee31f46548c9c90ff10e43cb887f11a6102441a847099432ef438f87c9194132c623284308fd31fa43014cad88ae3efc5c84bdf889e2f7a652c63b04a931d630b85169057069c2cd47ff977a10e41f087ff0de20ab43c488cf11a2234c4008f8f106a1bac59c86fd0faa11c45c8840906ee0aa461282ed252a2db237ec6f112f625dc1b18369002a2e445b686fd0e0620aa375c97b12ee0dac23983d714a60ddc2ff8c2f0ef62aac480872b17890ab64bd89770e821bac1b5836306d22ce45c88b6d04fe49d415682ec8fff2ef41f0871f194a1f245b68c9b0ffe2aac0668f9117220aa41788e69014e03f484582ff0fe91ffe1bb8bbd07c21c7c65287c916da326c21c897b12ee113c1d78275050e1ffc41787d508e22e442048ca910fe31d23ffcb6d177a10e44bd89770ffe3e843cb8bc50a8e32a45c882f5062e030c1244ca988c60aa439083c50eae317a652cbbd07c2328659c8c7d177a326c52983d71dc131f638f85ff0ef6326c21c897b12ee0ddc3ab8c2f155631f45b680cd257a3e443ee87d90fc22e44400882f11a611c43cb8409178a0c5c13a83af0d66105c46f8c5f234131f61bb8c2f155610e42268937075e20bc146847118fa11641198af698eb151c5e2471f993610e43a3874118ea234c41a84730faa11c45c8845508b21c7c57b876106ee0f141e382a903a2327659c83d714a5326e1b5836306d22ce45c88b6d04fe))))) (q (q (q (ReplayFast.packedGroup 6 0x21ea929c7d91826030c2268333084a24da81dc35f0fa93e6e49b8c13084a3e6a731c459207537160858dc481fb006400780fc9c8b1b4c3484e2d8c6e1f5c3ec8f9d110a095c09e86509c574d847158e2d027e398a670c51319c11bbe9298e451c5a0514742430386061bba9dcc4370dd94ede2208fbaa76b0d745ac53b386c60da45a253b186ca0dac4e653af80b642a29d6c25f08e54eae010801302014ea63a4859ca74f17dc26c4e51a38a13521ccce51073236145f890ef859a352a83bd0ef20ed4e968e99068a74702f42184cad889e32b2899c56522651d0e7208eeb059a3b521bdc37b0e8532c61198cb0a1df43bc16d82df1b3d4e1e6bd84749b7311341458db922e60eb2584c437047d2ac65588b0906d64e1a584cb0913454e863558708a2ff474c83a4a778ad245fa53ad3a114ee0d8c53a53a186d20d74540539f95f227829ceca971762033c4f3539b954a176c4ff4a41948228fc2ec8bb29483176c2ea8a40a73327344ea835b13cd45ce22691729db725fc2ed89ae99fb3b6c67e43b58ede0ed29cbc44f04e60ec41d7826d1af54e563168516a72710e49905391837a0c8299cc3f5034e4ce29c7c0cf14ad094e31b87ab04a54e36378872081db03b4013513386f244ca9c5c6ab23fd45fe1bc917e8f6719dc3d95389a4ae03fa722d253027204f47225387934a0d9455847438e8641929c2c44d0761350e0238d4299c31aa46704e2b827204d47155383a7064e1473781331c894e1609b813b1c554e0e7428e63028238b2929ce8324a63b9a190c637064209529bdc0d1019a29721d0c4591acd0e661d08398939f4e044e74edb9db639bc09f8e449db7050c0a28e2a99fb3b9c67e8e40967701cc03a912296130da45564af993a20d6c4e349b786ba2de24dac9b5136d0d061a0833d1db5273e55f8acb06ba26aa4dbc9cf26f626dc57e49cf96762c241b389ce936b2be44da4dfb887237ea3b2c0f10ec94e069c08abb06c626929c0c35b06d2269a9bfc63708b21944805825695632ac455f836713554df648f82569d5f116c48a49b786b20d744db4ead8a822eb272ac60702e9101631b8459080928367298e5503f23aba4e0c36306d628324dad37d13820d944da4af986d20d8c1b58af89ca73d3472981fb1d59484e37b844324254df61ad835f13654dee1b0835913894de63158be4a6ef006c00781b8a4c71cfc931537598321ff48de537388b22bda9b8c9852512427428d536f8bf2401c112532f888a1f647d08c130f12030c997536d83aa0acc1e448e99e4623a29b5c1a1049530fe3158c3ea6d318ac124536787d60aa489287f4a6cb1aac14d536381ea067412153619cd239040998e82a38f00448e3535f8022003c093535d808602c29adc27716454d66353874ca69718b40ce934aa5fb072c97e48c99f72232291cc74924714d5e10d82230bf206e29aac1d700d6088a9a9c03f043534de2288d36927318ac22880f5127148ae224922a9547060455153518c8642ba9a7d215251242744ab920b24814d360bb827507214d2e07b8244a6930df499e534783a2087a9a2c4390f114d0e3aa875925d91cbe367872e9ab718446ad5341830a4ac2795c44b1e551836382860ca67f10fc3c550b98d0242e299ec3eb12413a760c08e9c9fbb3f74665533b8e164ca299cc5f71f011fb615483e90fd94cde14c8330a66b0a0c198533385060bb2998c021003604a2997c6f106614cb602381b0a6570dfc1e253298552118c7ed53278ad61cc274ace951eba04e473053258f020e0421853238042004c07f531f8e7606141c942278bea089a98ec70b261d4c067dd912702ee4c02551c18515454c6e95f8fd924d94c661ca8275065d4c5e1e9919318554c5696187fea62709b413782eca61f137429e8536a61b0a0407c8330a61300fc07f530786fa0f1a23dc461089211ea3d4c7a908e54c161f583c4a60711948eb52ffa5fe1fd2980c7331f454bfe2128920a587111496152fd86fa248297dc40d070a0c5a77cd2d903a23be43f652f786fe1cfc83252ef8eba0764874891322594b9e2a3849f0de2146a6b5c5471ad54b9680186171de14b0e3ec8fa11f760e3489352bf887a062c7dd4fd7888a1f647d08fd6a54301040d84fd798263f5c3c452958fb23eea8b6c05122d94a063ed8819072149ee0358128a4cb004c00d80b0a4c71d14348526186660cbc8c6c0492319497624784890b29495e02480470759494e09d8e40a4973f9c8f85247876201341d7524586aa0d4403a9060a48318a428f86170b3948de2ff84daa4531db48e95227a3e2010c1d642ad9f320ab2908c2ff01ca4122907c9850a35481e2f185612007127c801520183c249da8fecdb1175d47e61b38b22a3ef06a4148c291076547d65d78dad17d509c6138826f06a14246159927700e60d4a3c2d0910f0947c61d691af052d47be2ff84d8a3d70ddc3a38741191943463c190d0a3c315842f18629093e16528efc5390e41476e0f081db004d33e63c08cf8a3a7011c02483b2a38f003c09451bfa1e200fc00c80fc9b4718b42278da29f9b113c0d48fcca37b10d423851b98e6605dc958504f88ca413a4b1c96312ca009a8d5c7490c5646aa8d9c5470a3946be1d686af0761469e0d483b30092090a844c465211132c61bb8cb09a3f347c8d38b7aa35706b47d1431b81a2) (ReplayFast.packedGroup 6 0x252c6ca8d7519ae0514601449d9b0a36ec6718145006213cc02c849c9c8b01f436991d90a72136a5f3d1d909b52f4e27f8d0a929700c48a7482789fe43741368827113b1ac442d8d0a904f209c337858d21ba0b8c15c889d0d560a241438da11b7e362470f9405028a226c4508ff7079650845f98c03011a15b465e941719c92276413866f0b1a13fc86e82b90f0609b442d8de51b5e44c40189135113630f47fb903509d2507c6ee485b8f061e042458e44904f13fc86e87830f0209b46ec8e0d09161b4c42d466f8b1a13fc86e82e30f061e0413686b5281a19bc4138dd91c1a122c42dc6ab0d21209e15c90dd05c613fc2c686b5281a0a84136866f0a721e0c3c086b9104e051442686ab0d22122c26a484d9b423c6436f88a10796300c1e08ce4904f13fc3c1861d085e184c305826d1af236446c4848b0d561cba337c2b90cde36546dd8d750d7205146e586df11420f2c60183c119ad19be35a866f006213cc24c88431fee1edc44d86df1b3e36146ec814500fa02340ff81f31bfa4764671458d85422f9a27fc2a109fe2f9a2b8c6f3000a224a27fcd1921ba13fc158940c89ff017486e82e3057213fc2b88d711b2a369c2c6828504fe22f43dac031113622847fb83cb206a02242748131027e04e461a907518e515c627f86bb057215c4018861f0f6a2f5c44e81f9104d1ed634c8031057216341d587b50c3e00c435d81f9179e209e45e889b11323fdc4229421206a22b42ac858109ba18e48c7458d8d5e1e043a6856d117a3f84a10457189fe371c2b881eb03fe07e40f98db71956335c2c6886e8ae313fc6e38d750d76017415c88270ae222b2413c84d10961edc450808b000e22340168c391b7e32ac3d2c3ab0d1515c627f8dc721ba017415c857119ae0f046e590d71b6e1e9461c86df11420f2c045802d19560eac8af47a5a26e001a2b8c5a70b6236dc3b18dca89ff341415c90dd05c6420c35d805d090600c430f9421206a15c48798899114221141e588ad237602248808cff21ba0b8c67d81f3027e04e45e984dd0c721a5c3998827102a20443d2884f1106216c7e184ff0c9a4c3c3a787270dc61ddc448878d055a1cec4a550838d2e420a8dac04d2369437667a82a117ce43747d69410a8431a6486a541f86561c22a0ac7832829454e34c8781074a1abc3a6856d09363f848f345c18db617049f250dd8572346435e805b220d33a64228c8f18a2132425e81530172380c6f091531ffe01cc67450739ac2016c6c28e1121661fe41e590f51892012442586c104da122426484bd1bfa37642988fff190e338c86e8073005600b46249073197550763c1842d08460d3c64387150a521b2c6ec50dd9ac2016c6c2842d08460d4470890b30a621fe464383cb00e643d404490dd18910e9e183940d00b636143658e11097a37b40a283a6a82f07ac8405403845a08bc5ea82670f3949fe0ff81f9196d47b6015802d183d47468e8889ea323455444c50cb8d7a44c2605cdfd1fee433244ec69923d9201e1b6880710163eb444e8c0b0db21a5c6b642a1a806432c1508dd8a197500c15c94111f5a0b948658d6085430b94a018d85057250447d68d610542338c8c88e110d820cfc1515191810249fa150c78300c6464485986b505425024708540385d20b94211842907860ae417286df11363fdca0b86bd283a500aa0bc2b928223eb4a0b910705ca33d2a0ec42908460b9417483c509161e0c30e842f0c26182c13686cf098e1cbca068d5d098a1aac3578d511ab23594a058d6ca82f505c04082e52837342c0338cf4a83335640338dd0a4ff0ba4263848b0f061e0413686cb24fe1a42a0bc42908460b9417483c4a82b1b2c38a541384164202a08c2b911321b7c68c540f8d921c52a06c7830f0209b424486b10d21502e34e857709e61252a04c3370e29235646a8d4d23ca365246ac48b0f061e0413688d50d221ad4365902f2052370aa03ce1d21f236fa46ac6ab0d5e501435e88d51ad9501644691311c3d500e35d86bd1aa950067d68a4b1ad214c46aa4c6599ea33ec5258c64a7ff35746c08a4b1905218634c86971b8d150e279869f10c2150a81cc2c700ce063219ec3112071018603082c7067a06329fed0bd1ffd4fee3c783f3227d4fe62d286c30ea5063635e818ca7ef116431b86eca7eb043429f937ea7e720bc41987d91f4221549f8c1bb224d4fbe0c1892310ba4f8a9f6c0310d3e126a9f5c2e521e146361d2918ca7d303c428d53e7936a3bd287ac02b058a43d29f2c05b058a022282dc6c720b5240e27c803712054f8e2ea88aea7c3188c2ca53df82ee166a9eec6170c1216529edc6290b294f6603782b69feb0ff43c78ff4a6df004400780a526dd4f5e49190d304a94f5612f8652a4f349b439d9278a64f10f47dd52fd906a11ca6e7c3f71b9d1bf631586fc993b0fa464e424185b209027e7c2c71f9d311e1188c469ba70fa497e4479889611e2215c1951ba50e061c09326883310ac00a86f108320cca127c22b049d1fae13887eaa7a72a6c2ea8a98a78b10dc9e25325846a4c929e8c75d0b8d4f3e2218786a79b110411f53cb83b2439a9e4c413078d4f1e1e0877a9b8310e46e0501587f240529e2d193047d4f0e8698f8494ef064c53b53c18c6e18cc57a53bf8d5a12aa9dec10b1d5d4eee31b89b0a6c33f643cb487b88b2)) (q (ReplayFast.packedGroup 6 0x1b0e3b98cc489ff002c659860b0c3215b42ce8ed70ee232ec27f8ca68c3f015427984f50b6f32f42138c1e89ff1aec27f9135183d13fe34c8055084e32f465184f31e6a2232102c00b0a2e32cc27f8205196e01542db876d197632d460f84270e4916de00584ad00aa106c21483b10532010c26a44ff80aa106c30584290c321aac35791af197a330c2ce84f3164e1cec58b42058016174c0aac4ad09a1002e02a8781040a174c0058d190d76055435791cb1dae1d341c183a51a0a187c817886b1132227c6538be1108a208402186bb1ffe325c0368553016207ac1ec41559a321aec00582050ba612b430586190b2a21843618dc70dba22647d688451ffe335c0aa857b195613fc26b41559b8e174c30c860b0b2a015420d842909ae010c27f8cab02aa16dc6ca4155877a45940aa8c648d87346400582050c3e174c30c860b0b2a1aec36185770af2304466184ff205e33b444c88451ffd1b0e10285d30c32182c2ca800b00aa2cca2dbc3b1071a2c62005c2050ba612b400584d68b570e9476b874c866b302416f8d888017015400591cb08fe34642d58335194e0b7465145ab801611fc2db8d18866b081468c86bb0669002e0058d1889ff01b402180550836182c105935d1fce055c124400b840a174c30c860b0b2a1aec430800b1b8e13fc7ff8ced0b560ef46b682c71b1d16ae00585aa89ff211c7fb8c21198613fc2d5c5ab1b4d13fe02a886f074608b435584ff2415002e43086bb040a4ff400586c30ec2353416e8d4a8ec30b2c1638d708d871b0c66682c719a11b0e02180550aa64592349cd51058e35d2005c20510c21aec037869300163ffc42488770d8615dc6e5872727f11b0e02180550ec2459a005c20510c21a4c037804300aa1b0c1de8cef19ae15dc005876183d6154c058400b8b4a002c3cd46c3840a174c430877b0d271aec10283bf07821a4c7ff8cd305ba3342349c6bb217916de5f38d948ae307dc8b342059a2a133c2b890770d2615c436187330eee346434b82050ec216dc6d547618d26133c60b45b78d761b7444c884511363fdc4508dcd00ba0f2c24187b50b6e00c45e883c128051a4e26786c31a321a5c2b882050ece2f646e58da90d26305445e889b113222847fb8845079616da349c6931b511b0e10286c30ec234822dbc6bb006243543da88ad0932156431c84dd0b6d1d8610287631a4d1b0e7038e050ec23822349c2dd19f516ae16e8d8e8ae30814693876b095a37f435d8db71bfa1a6402a860b0c32154c26b847f0b2a38141168bd3196d08b602183a3042649940db4205895a08b41028dfd113a135a102c22d0d86120c02a8771099e300c1028c0518221a6436b889b11323fdc4228bf30b622f845f1886f042e46d42b68570840b08b460186c300aa081443782170d26346436b889b11323fdc42290d50b6215b48da8cc6840b08b4601854f040a1dcc70c4205806201743b883cf0d8614e402a86990dae226c44c88a11fee21141e590d5093216c445684dd0b5e16ac61e91bb011231045f98bcf102a1f441024c4197ae330c40a8185110619341568b1a987b0b7c61e8bf31b1d30f616f8ca298071dcc6e64bd390822fca2b8c6990d560ef42498c111c3e35b486a8fe11679124e34c87270dae226c7fb9421093612542b88c08845b345468c8bd3045a133c83b422f8a9e2ce2116c6c3205e226429c848300aa24bc2a3854f0bd617d45968b39166e2ccc24984dd0c6a16ac258864d11062054116822f0f212f4e6ca8bd31b992f9e16e8d7497a736ec6db86c30906015438e871b1b7e35d46e18695111a0b7444d8bd30eda371a5e9c6e30e4e24bc449489d808636dc34c86c30c16186423f85951c0a1b5c44d88991fee21145f985b1196e337c1d1941290df01348d2483b9c46472c6604827997a472c70f458d9b963c6427c8c588b13373470490cd1c5113fe216841b09fd145e02a861d0c161464213851689ff055c199449d8a4e323a1d3c26d0d62216c6b08055130a361416283a68543216c6a54289a3ba226202acbd30b1213fc24e858d21ba0ae4136885b0d561abc1418289054201523dac05903e646ea150cd19026200c430e860b054204fc09c87b50a2e310483a8c7e8f6b130c69080310dbe226c7fb9035219a13a4622907519050a866c78d7d09861b7c6c0883b1135015613690dd10b60a1c14486af0b1213fc24e858d05c60ae4305861900aa36146b88d7d10de130c2ca882680ab09b486e885b050e0a2414186af00fa1b4c2c484ff0b1a0b8c15082b900aa34644378cd300b21ed436f486f8dbe22841e58c03198d015602a8be68cdf3f845f940558c1618642618595104e00c46cf8e131bfa19bc02a85ce904f00c44138da71b3a44ec2e74827a38619be0f5908124fd162668284ff89fe4374136889c893b163427f90dd05c60ae4136849d0d5e216c6cc8dd91af205143378daf0b121b7a337c26d21ba1274357885b09fe19bc6ee8dd90b1a0ae43c1882709d213d4384832b1879209e34c803122761262337d0dd04da1274357885b0a720a8426a858d21ba13fc136849d0d5e216c6bc81451bb20b8c6cc82b9281a1ad4446858991420f2c601808d19b607ac0ff81f91baa32bc2c4886e893b163486e82e305420ae4136866f104e2f4c369885b281a1a4c722849d0db6226c4508ff70796) (q (ReplayFast.packedGroup 6 0x1e0435791cb0431000e68785b1098a343c2d8848b0d6e0a3c385869500aa10b4211826d045e2fe416f86db1132227c4508fad0f9a3fc41e584931aa2244c369807d10b60a5480086af1b2a130c2d08dc71b6e43ac0ff8cab000e000c0268c3919ae05b43f54493867e148214ac6130c321b4c03e83bd077e400426185ca845f343c2d886b7051e1a543788055120608bc14a8bdd231a304442084810d6e156c2bb85cf0926000460a8895077e2fb22adc4c318010a5634a89030d6e1bc402a82df21f2226c7fb8295231a34842e484c31a290a5602a842d08360ccc14a8c5517e6307c1d1920a845f343c1478695120616c402a907721f2226c44c88a11fee3eb41e5855b045e2f7461a80310f6a40d4611858d066e0cfc4898c2c8b1b01ec01886b7051e1bc41368521185a1b4c42d83c109864004357858d188a168441f8c548ab741dc87c889b1fee343c2d886b7051e0154305861927da3ecc5f091cb1666130c2ca422fa0ee43e444d8ff71a1e16c402a822f0986300488e857717c2472c60844ed866e0cfc4898bec845f43e445083cb113222c444d8ff70902343c2d886b7051e1b8c385869500160154018903509da1a8c4df8139125e186c448822f066e0cfc31a85350ab6244c5ea91e88d87216c64f46a3885a108c098815327ca02241aa8057122631aa2d8c00b1a150a3e005828f1bba1c746f345aba09a4f92147c0550f061e04136848b051e36ec70684270d56312442d86911b0a00dc6b086b50d96384419f84b50a4b131460244b5858a04fc02d919b27c90a3e24587830f0209b414786cb0d221aac38d8e20866b3f4c2e7428f84da0a3c25a885b0d56131419a44b599f60b1c67a428f8b560a3c25a8e1d0a8e055225ac6b721f2226c7fb85b1096a00c42628c08896b16c402a8525052e1abc70f85cf0969187e3da8ce48a4b010c26185248b6301549468155005232122d5c26d1b7e370c6ba86ab10b63544445805b098a2fe2147c48b00aa1e0c30e842f0c26182c136828f0b56501c87c84270d56314442d872f006e35a446a8e2722a61eec71145ab8d3243dc6c6428f891601543c1861d085e184c305826d051e362421386ab1862216c39780371a961c74261877522a61df2147c89b1fee01541478e1d084e314401b84c31c0644742e7883a8a4b01546ff8c09223a1724413428f8d6e122c3c1861d0f0210bc309860b04da0a3c367872f24ea1abc70f84c51812172425ac4c31bfd0a3e44c8fad096a122c02a842d0f02106c30984230c3209b448986d300fa216c93a828f20020ccc3f584c303be172a25ac4b50e3a3594262833f0a42302225accf5067e14842628c1684331dc42d541558f064e82032c2dd1af9002e25a852500aa05540058427189214a430f8c1a801705542928065001612b402a85b11b0a31242948c87228a358416282c3180a08646cf45b18a4a0554032861f0a521aec645869318e20b7463983bf077a324c630914d0b61187e032800b095a01548a2861f0d46352c16f82dd17da08646a646a380ca002c2568055059a0b1c1658bf11ae20866035815104324d7230fcc31058e30b20aac1550d46187c6c246a38d4605542928065001601543928529095a187c64391451ac2134416187731b3d1a8e0aa85250e2e187c70c4693990e31c41638c6a8a4b055402a85270a4a38742138c511c22187e35d90468a4b1bc4005872082ab05546dd4219843213420aac00b1b66019402a85270a52370c63b91450d250196682815500ca00ec0bb800b0a2e015430586190a4a1abc2ce861f0d761a8c6b18df28d47453c7f088bc8c3f37b470984f30afa2c9a292c1550d3e1bc4032803b0016149435d86db1f66226c2bc857d1fee1c948a78de90eda37ca292c1550d3e1bc4032803b0016145c25680550f0610b43c0841b1bda13cc494849909aa20e441e804311560a5c18390e11c22415c199941d232e35820aac065001605546f686bb1f6615e42be8de91be61db46fc42059bfe109c43e415582aa019400585170bea0814292861f1c1a19be02a84271891187e02a84f5164e15f4709452580ca081465a88bd0cde13fa102c76d1c3232d47108055084e316a032c055040a472c30c860b00ca17d42ca44ff80aa387c2138c5480cb019425ac00b1a1d08b601b881c80cb081403284b4842f149c70e42158a4e3142032c4f309ea085c02a91cb009a002c25684d109aa085411684ff1fce06cc932861f18aa312461186a300ca0a9c2938525185a4514628461f80aa109c0a88529191513fe27a84f300aa013427f80b100d614942138d1c8a4b14a460d44ff80aa472c026860b09fe19f45f28296845b013402a860b241606d40db8be524c9085e02a800b095a21bc1d186ab2416313426884d5042e08b407781b4896b08140058517095a01543058b2702aa12d41d1821709aa482c0da8be5045912d610281550016145c02a91cb009a12b425a873b162e17ac2fd85ff16522cac50993ef14d613542fd8b2b125213fc29f89b889ff106c3058095272e037412444b5840a055402a800b0a2e472c2568bd709aa384c10a86bb142612d470f8427226a315225ac6990d761b6c44d88991fee21148a780010a4a148c25a8559231e4ac20aac00b02a908160058517095a0154659861f09fe081459386c3196e134c2bb847f1985) (ReplayFast.packedGroup 6 0x22e444988450e7a416c2ba85af0a461b9c412400b8a72000ca0686f102ca0e640058bfd000650340b28399180a1a545f886b5093a2fb416391910db512760b2839900061ac424487830f020fbe82b838e8733015400189850de210b420d8333281a13fc1cc86cd07de127463d8dd91af2355434a8060893b0e6402a8003130a1bc4216841b06660fbca0686c90d9a1ad42948c6b1926321c34980670d2a1b6c44c8fad108a133486193fe8733015400189850de210b420d8333093a0e641f7c055000645b402884890852186413683ee893b13fc24e8de089ff1304001449d8de201540018985085a106c1998003098201548b68051091210a430c826d0a5631ec1f7c06b02a202e483080b1203a376c6a18174873314a424e438f8a4e3032150c055204645b2147c2cb217d05963788165051d0a566248c2d275e30d2147c53900065034005807f0a721362144c1ff0d8909364378598845f01fc216842f084641dc16f839882cb000ca0681650d9a12fc37885f5238a21cc3b98cff283633d48548d1884332fec8e241658a724e320aac5271c21002e36587208007000c29c816500fe16c400586d300fa40042f584da8017002c2d881650006055434a82191aea354402d83ef112a0cdca0a8dc28433000c005816502aa252c7fb889b167a33d20aacdbb1b0a3584018869f09e605142d584988017059400181551b7e38340188699001635946c48205859a1af40a285c08017055413687810f0616c4245800b1c3a1b2c34886af1c3e05946df80311c1a000c02a9145040a3624645814500ae02243d883cb1fee228486687bb1bfe3c643b5884c8017002c0aac2190b62122c0b280030a72145c02a878104da109c355815524ea216c365822f09ea31246288c31185a1a641c7422f84da16c4355885b02ca36ec1178d751aa2016c44542198b62000c29c851700aa10b4211826d043236fc11786ab0e16216c6ba820506a2354419f8b0a843316c42458165000614e428b878104da00c410c8e0d0d56055493a866f10b6361435a86cb1ac2384419f84b484330594018807f0b62000c29c84db0d3240d44218ff70f6e226c102821921ee093210cc699040a08648f38d64843308142d8816504da216c3578e1f0f763c643b583c10c3e3682102c2050b6205941368d851b120b3435582a0840b16c42458165000614e428b878104da0b7c1628e0d1ac20554369927482cb16c4001805504da059410c820518122fe421386ab049a2f7442d8bf10d6e32245f64205840a08bc68e824d8916000c02a87830f0209b421386ab10b61a4435a86cb18a236346448d68845f122c3c1878104da36fc6e186ab0d961a42102c0030a72145c02a826d040a36fc21386ab02aa30e442d8d75060e35441638143067e412a102c6b70006015434c84c70dae226c7fb8f25040a447411784ff239616da102c0550c3a184c3058619040908be35b80030d321b5c44d8ff71e4a01c4021848b0a72145c02a826d0b9e000411784270d56216c618912b185908be20d860b189a08bc2958c8a8433059424580030a72145c02a8783085a1e04211860b0c3209b47068dbb180a109c3558c4910b61a446c284f51ac21b2c0a18e1106a20cfc4e88b0b098e12dc05582c31bfa2e045168d9f0bae08642ca8b7e82cb059468c8d05098e0934038826d10b61abc36990012242184c30c83bd11f9093600184f30d2a1bc424585390a2e01543c187810c16186413687210d961a44357824d1a9635b42638d5d0b2a502c2bb81c7107a2c9c33888ab0e4a1e3c37c83651755093635e824d058e363c0e384c71b01071e0e3940a849b1af436586950f061b6c44d8ff7229e0004a04818c82cb0594378848b000614e43c1878104da30146068bf90d2a1b2c24084f30d221abc608824d228e226c44c8ff71176453ca058495000a00046008c810ce60a245f68bf1058e063419b941485131b2c03e90010b4216e43a98c14849b301435c8c152232136a117c151017241a40588027032211d20e3cff71136451a0b2c6f100171c2c8ef80038016343c00181650a4a37620b2c00300163764001822f1c2236ec0188d0f051e1a7c2458055085a108c1368d85120631240248289052a244c369807d10b60d543f590010d5e054c83081650b42077c2618e13049a338c6fe8059038e438c86642959b3e36147088d610d820cfc45a84c303fe37f2144cd0f00060a246c2822f1c2236ec10c82951c26358402d90b30fee130c60542899b0a01fc83b82c5052a3582117c0031a1e1c6c70c40039a1e000c1178dc30e363732117c0031a1e08bc144449380da2032144c00b1a161314606871b182d08be0018d0f045e002c6f0871b1bcd08be0018d0f051e1a5411782190926388c2ad8d690d7a0b3402d82891679156e1df8e270d7217242618e0287df0b341f744938f061b2c38a8337052a124c16f90ee892733d41f7c05b031908be68784c300fe000c687907707de1af435c84931fee1b7c45083cb045e36746ae8e070f6a0f0466f449380fe41dc89c43ef80fe41dc14783ef1fee226c85d43ef80fe41dc245828f0d2a1e0c3c0826d0db622841e5822f1c061b2c34886af0e361622117c031219a447411783ef09263482001c00319f5124e02a826d0d5e472c361422f80aa36546ce8da7223a472c653421980aa)))) (q (q (ReplayFast.packedGroup 6 0x17d44b888f512d615642bf458d8cba195c7e2457fa2fa060c3ed88650afd13fe29185d309fe14ac2a144ff8a46174c27f8543910a166227fc53909121f6460980c31f42251c378851b0a4616941d3c9250bfe23ca1c7c523071e14e427f8543074e16344428fa1128e12243ec8c1301861bc428d85a58bea257a2c6c5d30b31150e29185390be215f44af43a792d6259431483a689ff0e3c29185d30a72111411c867d0916009400b84890ada4c6c27f88850b1a17fc2cc81b312ca156c47a813122fa060c3f088d3128e1bc48c08543007a135405682971d31166631a864e8b1b17ec291458987ae11ba2bec625074d156e47682ad129914ae22287d91f42411460945258fb23e8438f89228a4714e4679438f89ea13cc1c745179fb2251a27fc7d91f42248c2be912687df1224247862307de13b62cb849d8e6605dc6c543ef8912123c9f043c58cc234a433086550cb634ac7e243bb8c0a3eba1d3c48d09124b7c28c83a58de20e66061838f9c1e251a19cc5770af2362a150c4891e0d0a561dd90b6851f055c8784289830a060453642679632299c0c18a0e849b112c912422f8c82199a116c69f0459085e10b8eb70b523c2210bc5a70b4a3aea0b2c1651d3e15dc75241658af615e478141558a523a220a0c2d300ca0b5c7a540659ede0b3c7ad405580a2002c4cb92f8801709b43c0878300aa000c24489850d6245b4a0683830016050410b8de9045e366c032856d238a35f46f6815509121e0c30e842f0c26182c6ac816509821cbc5ff82891be905966ac82dd1ba2506485f888b1bea1b246f84065842e002c6f68217001608bc6cd81411bd2000ca06805500ca472c65981fd02ca37c436586cd0d923744a0c879b1be9059610b805500ca000c8b689850e161d248a891c480cb085c005822f1b36000ca0686b51be60594032913082cb002c10b8003281a01548b68383028237a46f9869702ca37c444d88b90e7a1c9c6fa86cf0da237446ac930b1af908be0a0800b042e37a402a800322da0e0ca0686b1130a182c30c83a510de37cc2cc8cb3238a15ec6f6869722a2059636586cd0d923744a0c81651be9085e02a800322da085c3a4822e842f01540018141042e1ac4437860b0c32166411742178006085c117c5472389085e0a08003281a01548b683830ada132c25e821717ea367c6ce8da71b321a5c02e81651b521b243688da51a9a222c6b842178006503410b86d10d92132c83b822f20e63012117c003099641dca0682170da21b2425e805522da106c21483b1034e08bc36f88991f5a09346aa8de1120e35e2126ccfb0006503435a889900ba22841e58fad02820154a00824d1ad243d4674424da16635740ff8a1a845f2ff45f88c0d17da019c4454217800601548b69023028305040058d0e82831324001400b800605042668003281a1d6c10b800b0542000a10cc4451f92251a10bc00b0282000c35880550c16186423f824c842b0f84811400b80aa000c4c286b109121e0c3c091c50016055682b8d868017000c8e28055130a361c00191c5028213340058055130a05543828dfe82ab000c3588141099a503436491c5001601544c28155042e08648e5886f0ef50556001814109821334a0686c9238a055400586b500aa2614216841b042a11fc133877d045e48c43c689bb0a7e2cc210bc003028213048e28155001601544c2857b042e11fc133822f0e0a37746b290bf1e31099e6bc8d711a960a3c6c8422f858e0b746a642198e0a32f210ac215042f1c1470f42158d2e1b5c38288991bba359478c884500ce430a0b2c7272186418c39e41558282002c00180550d6226143058619099a38340aa847f10de166438291c482ab05040018d85099a37f427f8dd9281a1ac424487830f02367c0b28d6120ae05520b2c2c3217e149c70b86c91c2105060018165042e086410b805500061ac410a886f22da0e940b2940d0d6a08bc6f28caf0d2e00b40a08d7905be081436c8d5511420f2c04383bd19b508be13680030d62216c67a800300aa45b410b826d0d62216c11781410016016c14a91c0842f0154001816500162614183940d0d6209b46048bfd084e216c3658bdd17e230145f68c0d02860b1c276904a842b059400186b109121e0c30e842f0c26108c305842904da085c5fe885b0429085e0b28003281a085c3698d0a842f0594001821704330e9c6ec421782ca085c6cc93af1aa9085e00186b109121e0c30e842f0c26108c305842904da085639783c482cb12b429c84d9042a050402e800302ca1e0c24487810d62415c0058055042e41dc0aa85271c3a109c8e48c50842f14e43c1800309121e04358816520ae1dcc39142158f06000c24487810d620fbc0b2c00302ca12b4005853900aa26147068705043105960b2838f0006002c02a916d00ba08bc89b8141011200ac10a8427042d05060058055028a05046c4842718610596005800300aa45b40b2805d045e0ce46b28d4b084e051413391c086730154001916d045e0174005829519f6051489b93e4852b000c3588055005a099c2138cbd215221bc6d0426780061ac402a802b23da21bc14a416580065034364870b0906002c35a805522da0e0c4c283070d6230245e68bf117da30542138267058e019c5ee90a902862fd41d2886f18222f8439387bb0d2e201c44d88990672) (ReplayFast.packedGroup 6 0x25742c4854511e2000c488844b091a25a42a084890586122c26885d309aa1c5c38586890d06007c38a863509ba36c4325894511063f2c17c8859065e14dc76593eb0212156a2a2c4890586122c2c484d10ba6005c4ae8717091a25a434486830cfa1c5422f853b0c6a4a9c4a286d10b49005e161848d12d2162438b86c30e16122c24484d10ba61c9c3298883110a21643ec801711e20d8c1b58369129224d44a282f90c6a137429b81090fe9005e2a2893506be0d944a48945002e030c30d40178cfa005c8c193368e4f123429d89688d873b9c2a088f10a8a122c244893509a213542e980ab11f60f5c239883310aa16622c4c48d12d214ec2c4461b81de2c2448845899e1e0b0e31a848d0e4e257430d871b0e3214e43978885111e3e8441a8589089a0b0c22c8457123a252411982f90d863efa161c95d0d06007c2d2823108721e1c376846f0e660f3c3e5800b04fe24d48e682dd05863d22397c5390ca11c9e30d84470e361a2434192250e29186e27f872711f61c6429c848d0e1619f400b84390b4a25a44a983d30e5e11bc22b89490c6a13743288883110a21647d085370b12042422882f90fea186a397c82f10663e8442a901b24da194c399896f0ba61a8a393c71b0d121a0c4ae8715244a112c2d2471f8bea1dd2373c57f1855186e14c832e891b186c27486890d06122c24684890b4a18b42a393950a321c5c7ba8f7b1eba3df435d86990dce3b3421382b91fc600c473082e50e2a3d1c19b903886df0c441b746e78d3200f41698fe289db047c27646d98ba633ca30dc0030a721b6430d89108db314fc478461b891a122430d46d188a203bc12181630662478c174886e8d970424061815c8d8b115c23846c380160cba360c441062608fa35cc00b085a106c197461b8c5a186a351c62b24b91a8643d8f9f26411a4e1f592a28d1b10dc9fb467388724fda32ac4510ca919c68be81831e6119be42988888cbf176432f887a8ccf17640e083208cc33e8480d425f84be11ba247c53b0ca106b62a980ab02c105060d6848e80cb0504032465fa016193232ec00b22dd196e23281d1233d19663a485f91055195e077815e8cab03bc7e5461f84ee0d947944581a57e49442c043938726234c20387fe8c3b17d42cd461b81e2146230cc0f1195905960b28ea28be30f9c83e4477888e0fcc23b45c98c7a08ac2ac87e910f5123e244848f0c564ea22e0c62d01e2092a2d7c4470b5d16e631692988a8b154c2a244ff8bfe13fa2dbc43f0f8649b22d8c0ab044916be1bb83db076116ae3ec85428b5318d429d92a68aff217432944ff89fe11f44ae44ff89fe254c2bf85a5800624422c6c8851f4249b22bfc4ff0b4a163433e868d0912123c2bf86fd0e9a16a4496892b0c6649b47f985228b53123c24486fd07a20fb477d873b12dd16962be897a8a47148c32844ff8b1a000c2be84890b4a2434485863309fe20bc4198fa110aa406c32787330baa20ac48445a587f216943998377185d169680d88d3106a13fe1fc857f09fe11a4001891106ee005c118844f033e47c41d6800b1f7e02d44a4458d89164f2a2c4c9690f2e25122bec78d0a9e19aa2b9c46123ad156e22f903e867b1a8419e455186221432292c46725a9145e302847489ff122c24485ff0156135a277c48b091e4f42276c4671f490fbe2938f1a878b145c491438fa6c2306219cc26904d61f1a150c44727f502d64788ca112b9009627d894680070e3c15084ed07de000c4b5931b0672156c1e280b512d608e42458025002e122426980ab11ea06cc0c18eb2878b0fbc2768003071e08e405a83c51d4217fc8b043c592d6060c2ff88f4816b13b400183ef12d64c6c2a9855a80070e3c00183c51a1a343c2c68f0e804711642c440038006122c244855109a1000e27f83ef05420e3c11c8017004603fc00180b5067215f205acf0b0cbe3c52001c0170472008c27f80ff05420e3c2d283390a4a25a498d82a10452122406784f901ae13bc472894711c6231c468844d1f1e248c49281770ae6235c40a857f07f218c446e80b51f8a10a400183ac8b4b005c11c802309fe03fc1f7838f0afb257c47580cf0a9e39ba292c48d091e21f473d86591cf90fbe29285f107dd14964bd84ed871e3e1c2768969091222143ec8fa11826251c06186f10a8e146a276c2a109da22143ec8fa1182613e44a344ed871e3e1a1d3c10918650a862be838f05421114012801f002e122401184ed074e14944428f870aa6258c47684dd0e56033c90c43a789da0e9c2be838f054211144b5895f0c6a194444285530fb21cac475457f8916122405784d689db151c2be43a78afa151c2b6857f071e0a8411c8229091218bc27686350ca2220c44287d91f42248c6099127128e15d42bd881509e20e9c6db8db51f8915fe2be838f0452123424486050c6213b43288883110a1f647d089231826449c4a380c30de2147c2bf85750af6205427883a7091612247bc8f730a5a1c6c7bb457f891a1224318838f0c0a13b432888851f42251c37887d91826030c28f85250afa257c067855311d513b62be838f05421114244848f0afe154c2ad931b12d613b492e45258bea14922a2c48b091224ea150c5450542122432c865f1a0a340c7e2457d871e15162448f0089ff15142be438f888a148c1c784ff0aff174c2f585fb0bfe)) (q (ReplayFast.packedGroup 6 0x7c47dd42a78a9a4fa2031c063054d228e1f088a2912f14fc44b4a178c52285a46fc78d11bd10a63c084288b6b17542da48f5801623d23e6c4330f9930061198fbc97ff016c87a497587da25d2249c04109252476321891c9223004c488420d841a46d2216c41f0859216e137885a97fb1bfc63e49178c52245a424c46310910a9e16582a69147118c4514bf9834636e246ac44f11a9100e20192fa863b110c18e488b87c2222a5fad40d239d1fbe2fc87ee97e70fe491c489387da37da216c42d11252fc61bf873097db068469b4be788b2122a5f1c82d0f352f8617c860c97bb40544c2865884bf097c3274bd99aa6220a5ebc0f31fbd1b0e6e0882e86871144361434186820d0c743833f1d012f563ec8bd3910a1fa2346c6350dd904de21b84590c6e1a3423881371acd2f4621b8dd6979f14fc84a489786ba043c44b4bcd887a1caa5c0c46307990e8608683a08e730fb497746758e721cdc33a4b7f8fb2221448647638ed61d8c1d94b3b875e12741d646638f1a198a597cfc90f0d25c63789344862325c473283111cd125ee4bd8407263d0c3e1878c4a961710dc8c9918a94db18dc23793c5105a20cc0618f9d10aa095c32881090a720572535c5db0c9d299e41988550fd1290631b8dc4942f151c6674a15823e0d3a507c54d02c527463c68ea893733b4c76f82bb1de9264e1f5877a92f749b47dc879a92eb0764874493192ea4c4c498497587d624c24b7c3691cd124c64b7893091d311644744133826639321d0c3a108e525c618a83131d8d25be136826f1d890bae051828105d525ae06880cf14fd21861aa8861069d25a629d89ac84e30d54138889c92cb1d749b34963923e09524afc37724ed24b600c800f125925761bb83df0761254e22b835b26e9253622c83631ade37124a5c467118925266a987d6928b119c08f825a927b116449dc6f7121524d623388fc925f137429e87c110a61e9c0a484fd0a6a01fc24884ad09ad24b632088b102360972495d00b0fd124a6963814c923b15a40ee85ca9223008400d88ca921b1764457490b8872497c23847a38f4649b2484c3f9043d241e3ec8fa126010986320826092073e747c1490188664c5a47ec641118a000c11e48fb8fb23e844918fc10f0d16060c5858091eb0c941948430814b029404c802691e702e4023800291e30b848d648ed9f4a23ae20982488d0319fc1f083770d0219dc42448e5930a4e2c28d48e387662614920474d86d2342495e46bf8dd21c2202bc0570d7d022e0f6808a8b0b40cc2c2874c8f9f051c7c4823e838b05a41ba87cf0389237e2fd8774831f248c0c78c128b6b156431985b4885310a420d800b075a1d3246ec15320e9000e0018fa691af000c9b748d580064e1a465c003272d09ce00182729183000c6a148bb800635ea45cc00324c522d600191da9163000c6ed48ab80064d0a451c00323d522760018d449127000c696488d80063852445c003203121f6001893c8fd7000c3f5487780062402430c00311451c3e001870e909b000c93a484980063232423c00318bd210e00188de83c7000c0f148418006401a41fc00325d920f600190089077000c93448398006314a415c00320bd209e00190568d23000c34840278006009a3fdc6bd00b60b5488386bd0d360b543fd482587c24082410c145238520762ac9278811700bc02c808a857f05b41058041057d1fde00587f71a6230c418a8d88901b01bc33b82b6900f1aec8ab47ff828a264a3fbc00b0ffe1fdc6a047ff86220c3c626469f8d3e00f418893108fef0c4c61447e98a7e3e1a3e8c459086e08fc3ec8e2d1a751f361e986a08f87000c23182f906ee3efc6de82370832495c0138b3b186d1d0e22280d7250d1b662128417075903b600180e101d90a2600180e91195099e14482668d471a8c36c8b310bb22cba36cc5db0bae2cd2351ca151432175450b464b9482192a341c0030d56228a00ec003003a0362325cbb51772175c52145a596ce176c51442c58e86169472482c51db1169616f82c71c7d148e1e8836508e513fe1ef918889df0dac239448b86d246f222ac53f0dd90eee1ba8822828311940e883df233d02d61dd8fb6802f047c96c400389fe122c0018911002e174c05a86a30f86005a05ac733016a005c2e9901b11a221540a0863109de192a0a0c523002d02d6341895c802f1a0c4ae86d90d0623c447d85a50872005c84d891d0b32220c4478869106a02d4239847112920f3c1e983d708aa254c49a814106ee0aa44b7933d209e40840de89750f8f1d3c4044017802e0d8c1b58369129224d499489448f8723ec2ed896e8f77452c44247b7823e1ed623390048f3710cc1e9846e8ec3119c90d47538eba1a4a397c43921351b6624586830db22572291c5d30a451b6636c88851f42005c21c87890de2154c39046d98c6a194432785390db11c9e2938f0c868304241a046d1810a05321a0c34106851b0e077832c8d131124917468385821692167c44122f90b06225922e857b230415e82cf05a60aec7a242bd85820af47a0467d8f1e1df223cc78f08f1192e31989748c37112c76545898d3e240a2bec78f1e55156e2ac818524f115166a7815e8a6f002c19642c19e7e0b047a7448d8bfa15f200bc0170917425c4bd424d8f1e0932244c11f26050b0e05492f2803f0f947e84017802e) (q (ReplayFast.packedGroup 6 0x2fd436683ee806b001c725802d02da082c01a8f1d0d2e00ac78488db05720b2c01c8efc806b164c3f9402b800e130472540079e2e001c76e82171e1200d42648f1300563b4419e8240805700b4015803509923c4c0038edd042e3c2435d86b1010e12d48e280791dfa15b42b88eba806b00ac0038edd042e01fc0168f0d09b200d42c591c51da100ae0038edd042e3c240158f0d006a3b44043807502a900d60038edd042e3c243ff8ef2805700b4264850b0a123c4c73b8f1900563b4416c803503d607d40318eba8057141c28584c90942127c0038edd00fe00b40278087096a006c03c8223114a06ca003c02d0d7a0b34003802b0f621ebc80988450116127c0dc84c9097a142c2848f131e1239dc78c8fff04f23aec1068ed08373022c24f802b0f5e3eb42908337000e01fc016804f041e3b441d189571de63e5492c8a4b03724ddc88a8e88841f00ac1e588a1059a47ca045c02b07962284166802d054a432c78e402b8056022a031c16d009e127c2858507114a3f9a015c007059a00b435883a31de62ffc73b802b093e142c62b8f0d03d647ea015c26d005a001c1d1868b1e321a5477980611d1223cc75d8b3d1132211416686bd238a162c7898c2d1ffe1a92003cef31dfa0b8403f802d000e39dc0158edd05e21af43fd8bff1da20f2c8e5833e805700ac10b8f0900ba313c768808700ea01e47448ebb03e61a7a003c02d00c6085c003406380fe3bf476e82f10ff63b4413691cb1e3a1a5c03180611d7623cc74440079e123bf41708007010e01d403c8e891d7604e40f9839f041e3c4a003cf091dfa09bc0038f1b05c201fc17991451d1204e4294839f1e1a132478940879de60b7c10b8f0900ba1aec137802d0d6212d477e80871cee00ac09f826501123c641e588a122623c74152870506ad021e78486bb00fe021c75d81f3041e3c4c26c850b0ae215b48e2420f85be1aec01684c918363c3478c866923f5021e16f802d009e05b447980271d1204e41cf8f130b16083c04391c4873f3c2435d807f005a174c0ff84d9011a142c1e582a5067f22848988f1c800f0b7c35d802d073e3c4c0ff90291132228442283cb1ffe14c40038ebb067e3a2225ac2e310dd0e7e2648726867f23cc73b433d83fe07d43fc8efc842f085c12cc2df1de5085e25e8f0d097e3c4c10b8efd1de620840fa87f8842f12f478684bf1e2607fc4108ef281170aec7684087988e3f9a01cc6b110dd00b67798f170d8e3a2401c8ed1005a021c784808b0b42132c7868259042e3b748a283ee842f0b1c10b429788fe3bf212cc2b905ca3b7410bd0b520b5022e01684cd010e3c2401680391da21ac402886c71d123c5c04591c5042e0ae436f833d1131085e78b8f091e261aec75382591d76085c7ff81f1109622848898f1d08fe3bf410f8ffa84b30a6414b8f1700d63494693833f22ca1134136877b0e820e7c6c38705108e40b4094825927450cfe78980ab067e3bf416e8c230d450cfe055847f077a3b7416388df0d45022e78b802d010e3c2478986bb00723b443588051011611fc78e86970dae22644228fff1d760ef476e82c711b5022e78b8efd05ba1b7c44c808b067b0b948aa8edc8117408c14c4087898200b67538e4b005a021c0458f09097a392c76e805b1e2e0b7c19e408b9c96021c76e805b1e2e0b7c753802d01160cf678681452381022e78b82df01163a9c0168f1709923264789408b9e2e1b1c74480391da23a9c01680871dba022c78d86950e323c62045c6bd00b6014419f8895096a1a5473b8f190a260cac46e40879e2e0b7c89b8f1705be3a9c0438f0d097a13247848f1300ba440a043c2df028a021c0468ebb03f20ef477e40398d8e3a2478b8ea70072019c34d82d31dba30dc725808b1e321aa419e889b202623840048e77060e012c28988dd0d7e3c346188f1a867b3c5c169880700ce3b7478b82d317ee1b4c1a686e90e29022e72580671dba3c5c169803904ea0cf43f890130796226c8ab808b0d6e3aec5f48f1a986f3c5c1698c372026226c2608807900e3c2261bc2d311c2002419e8e77060e3c6428990aa97ef46dc78d47f9877a3aea363cea70d8e00b43fc46c78d8e1fe672584c11e1214a42658f0c8d8f3c5c75381390d3e07e40f68efd1d760ef476e8a4b0ff20f2c9f2469f85be1a7c352cf09097a2084786469f827209942988529186d0aee77980678d3e392c0338f090576130478242bb85761a9478642bb8d8e3a2434f8e4b05762fdc78b91751ced1b1e7e78f168d4b1a7c7258067098a3c2234fcf170d8e3c14352802f00b61af434f8895040a30de78c8f1b0e323c32363c02f00ce3c2478b869b097a081478640679e2e1b1c03382bb23ba1a6c8604c359f5a465c5258e8898631adc13781450a4e46c436d8f0900b2228475d83cb11e6023475381fb221616ec78948bd8d7622f443588991d4e21142498fff1d7530b60fd81f51d4e23cc75d4c298eae0dfc1e34c238a96421260fc56125d123ae12e825b0c0a23aa60dc58b19c10a76169829c982f08d441d8418982b2c745398b39166e286c5bfcb7f185530461988c0da2da146a605c46305f20d3c80287810f061ae4381882680cb01947664c09886e163a0b2d2af238a0592602c733118e406a601c43718064c840fb81fd27863e0a601c437105a20bc7ce87d91f06) (ReplayFast.packedGroup 6 0x136a173c5db24da49e4468860110aa29aa170c24f2292030216fc191049d0b6632082d3841e08f2165cd77047d0b1e49285db0afd0afe1b186ec85770ddc9c242b7804e06c40db80e326d10a762288248845f17f411742978e62419430386170a3a4712147c15121e100b6498802c851324c460b427b926223ca13cc9311259029649880a484df24c449a426d926223f2132c9310d01096649887c2849f24c414440ed926203b2001c9310005090649888d6845b24c446a421792622302109c9311175084649888b8841f24c445a420d926222c2105c9311155081649888a283c724c444e41c7926222320dcc931111506ce498887c831b24c443b4171926221320b6c9311091055e498884682ab24c442141539262078a099c93110810406498883e81b724c441e408f926220ea046c9310d21009e498802681171bc46f14089834e17dc043ca170c2e400a03cc243048a104c033c6050479018e227876480c318fc2f4866280bb18dc4a6405ba46649b202cc6410a960b9a02bc5610bc2172a01ec28318c500ee0fb81f31c8d00e674581331cf100d639186e90e4900c61458272805b048c0908027116a4d22015c2f100860bb2003c26d004e0bfc4159185056d00160b3805f0f21000677980051dba00e40008e4b000e3c14018802b11420f2c02b8e8900ea00d478684d509b60514369802c806b001476e80390002392c0038f05006200ac45083cb00ae3a2403a8f1711363fdc81a84e9202609bc6928d27006a08b42a88e771da202e40a99061009204a4233889d20d204041a28451086205c40b780378a2e08f201ac539000a3b7401c80011c96001c7828031005622841e580571d1201d478b889b1fee40d4a108899108a09bc34c8d231e32154c38c8f1b0d6e00d478484c31e2643346108f1d1d4e1a9c01b813f1cee41844798614806f00ac44d8ff7000e3c1478b869918423a9c01c80011c9600c445083cb00ae3a2480980051dba09bc04688f1185a3bf473b84b5120a3b4201ac03100ba22b4044852f0a5a156409f91a8805b022402c90010b763aea015c0390dbe3c5a002c0071e0a00e478b869923ce000472580071e0a00c478b8699040a3c340028f0909863c4c0338ed104da016c01c889911423eb41e58a4b23762ffc7448c2d1ced001601c91911e2e00e4016400180723c5c0038f051de6001476e80671da2000478684c51e1200ac8798c27052e3c72015c0011e1a13147848f17000a3b7435e8ef30072001c7828899007630d401b8e768003000478c8ef3000a3b740338ed1008609b478b86bd0072001c7829135006a3f3c73b8f091d12054405c868b065601c4855908b0a2a2352000cf17000a3b7435e8ef30072001c78286990db6018444d88991d123fdc035822d1cee465c0a880b91e121314786914f0002436c0c640059de600e478b80071e0a349403780050d6a1aec78484c5098e3c34789807900563c64279836f1da20b9432e86af1e3a44eca05402b9e2e001435d8f09098a3c342638f130d6e3c6c01c80071e0a1ba436f889b1fee404c7928e7700563b4401e8c0f0a1a173c27483071e3a1a9c384402b85ca109a002c0050072001c7828f170d321b6c7f184e900763c3427991351e3239dc01584c71e1214a4744915921560cac768402b800e3c1401c8f17000a1a6436d803b1e1a44d473b8fe309e63c64275889b1fee126c2b6901309d23bcc6928f1309a20cd42b78c211e3a3a9c0158ed10a1a09ec15f9159060e0c3418483831d763a24440808f027a018c05580af0426268c77e8385049d018e28683070d4e00fc88d93ab02de02b4489846321a21c2201dc0071e0a3c5c34c889b1fee126c2b68899108a00e426784c51e263c2419a8c211ffe3c747538ebb04160afc0b687f31da1001601c8f17000e3c1401b803d1cee3b4417284271e3200142798f0d099e13140ab8f13117a3c22002c039000e3c1478b8699006e39dc01e8ed105ca109c78c86db11363fdc01d8ea723963c740028481092a15dc6408f130dc6131c2678f1b1e123c348a281548073018c01c8e4a80c7096478b40399e2e021c01c8f1900c63b7415c8f171a4a349c021938b1de6125c19282dd052a3bf2031c0631e2d00e615c8f17000e3c1477982df058e0b4c16e8e4b1dba3b4477e80391cee036c2c48e89228a3c6a01cc47f1e3a01bc78b80071e0a34946938bdb06963c6c35b808b1e12131426380391e19022e78b86b7000e3c142938f0d099e0a3c78981eb042215dc8b38eba810f3b441698ef280f33c5c0038f05007e01040218e771d4e3b442bc830e80c70b1c7794039838e3c4a01acf170d7a001c7828699211e226489a8c351ced00b600391e51e0900ae0038f050932308427984f51d4e3c643d28e76800f3c5c0158f09006a3b44003884b11421a6c35d86d6800f00e401a8ed1000e392c2658f0d099a3c4c0158f090d7600b47ff85291d763a24249815100c500e601a8ed1000e392c2658f0d099a3c4c0158f090d7600b401c8899108a3ffc2948ebb1d120aec76e826f11e6018e779829d1ced00e615c80351da21a6c015908f1e1100d60038e4b005a00d478e8593054a0d5c1d591cb1f2a02bc0da403580563c2435d80071c96133478980351d763ffc42588a1222500d60038e4b09963c340158f091a4a01b401a8edd05ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c146b5468d94a21ee43d289ef0eaa14fc4f7883b06d221fc34687e9178622144478fa1106a406c239873307a6201c5d3468d86d210e4346483b93de20f441d836b16d6119c119845105f21fa44428fa1268a1bc47e586b9166e03d421887f506fa078a41dcb6b0ff620ec5d3483d887227bc3e1868d971e115c346483b8fd20f4c9d6482188ae2e3a3fdc2f908a2119c1198c6719f241440ab835504e2048c09087fb1b79201e6d1844f06ee0f8493392011222084c0f192108fff03ec7ef47fb8c1608b23f9c885111e4b0c97e47b994a217c44f787f30f711fe622b89008fe72aa43f987e9110a1f647eb8c2b089a2e9a3f9cbbb0fe31bf45c747c386c62e3a3dccaa90f634b3c5b547af9fae2f4a3d2cbcb0eaa27bc3bed3f515e91d562f88bba87df0fbc3c347278e9225da37eca671941050e08583631b25017621c805c826f1f4409b8135826a050c9bf46e386d226da36dc53906191b5e7eb88848d8f24ac52046c3882a3be235fc627240611d402386ae8d771e3490e46b5889e480c3138c6f03521abe23282d901722312352d21718751a7e0b8833487c711741f191e28d37113413f837716751a66313822e8d2f115c37646918e0a1c92345c70510e51a0629c866f8ba60c32334c7970c933fcc24743cb8e660f2a279c35b1aad12d6399877a890f1f5c46386c1128d12160cc900282cb05942798229090e121431a84b5102a3cf444185d3091e19244b344b589e618d44b6816509e608a42438485096a205479e88c70af6449a330c7d71106231c60990450ca119260b2844509e608a42438485102a12d43eb8883118e05dc6098651224e1e2406185390e661bc481e460184fe49f21c2c5f7070917f63a491e08be7221424745e98eb216163aa808c8b070bfc10744b582ca08a42438485096915ce399895c89eb118432184f50ae514269a580e50906083428445798146374c04b80268a531524972451987a623a20b2d09702ca25e227ec6c30f3513a63a48d3484171df410588728943127c184416582ca243a241c0e501ee009a240c49f0a924f7428c447f8cde041a0b2c48302ca11fc47c85db12d911fe5ef862b0ba6121c242847f1fda030c47c85d90902246c4a88973045618dc21f8815109e231c3c3873323c214a223fc47f11f2174c2ec8481817625ca23fcbdf090e121448d88f912b62544115863708b220545f1439388720e4c80d44278c6e10e422c865108e204f412b4165890605942f9896d201a26f495480c312b6109c37b894282cb059423f8ff512b511fe241856d02ca17f42e9847f12b60ff4407447f8e6612042438177033e160c43288cd24da25420b2c483087215b42f984e90ba611fc3c3926d0e6615ec4a8819f07f2059223fc5f30902121c46388cd119e2194429847f12861144250928f048617a44a844a18902121406180ef0af213f223fc5d512e617cc2e98487090a11fc250887f01861924477928f102a0dbc05585848be7174c24084870be618044b3896d1f2a45744a189510e7649b446688d310ca20d42c1852302ee24cc1ff8f808c0317f42e9896712b618b49a58fef21b203940c880a507fa4a7401345fd92e617544b645f3937a17cc18789548be718d40d085d30be6127c4b345f38902121c2428d010b362054602452d848e4aa420a841301d20374296430f8a8e0c3a266c5b901e218b426645e982ee1cec2c144cda6960644266458b833e29dc947824f03ae024410e45858902121c115891924da1cec46688650b0605dc1f6822486df162c96b819d0322144a05dc64317be1584315823106de3e8c23a8597048a1d14209841b094a161411e80bb02a50dbe3218561033206ac2e787b902a6009c25c836e8b9f190c2b0862b046209747d288ed02a6108c87e44a18dee12822ddc451247d162e0e992d525ae01e420e8413023611d472a824e8b130ac4046457f8ac2179497445798a8223ba27ac27b0479120e2418973212e25e427a92dd123515de3cb835b119115c62b481dd032e3ce22b7c6431f5d13d631b84f48aa318d429a44278902121421393448a6314f427e452f83960754127452d8856144c106825a8a53120408389668a2f144c475447f8902121423f44cd8492104c289825b11da073c266820c8a2b4b64289c4fb022e009a286c36908b23c8c8de45099f1a096a283c46703c6096a280c4fb08ca18ac12d8fa503b6184412782e109d513ee08d92d289eb121c242822b1e7913262fa877a890713cc3198481090e120c24284c91e7913ce84b897889d7036c87244cd8c220b8224bc11b092d13266888d07097e3402263c3e1233d08be3c6822e898717cc3208662896b450449144a18902121427d87968933189c94b4497822e036c2dc40578c7e015a137c4511f26038c23a80f504dd125621b83d3221a30aa1ccc377209d0c3624f830d0e6631d49ee86f107323bc223fc7970dee109e46788530a010fbe399878907971bc463a40598c4a01621d1cf7f01190e7e055821c870b02ac110413389c604ca1b7c6432485082604283d504110d5e14182f286973fcc80d433f8e66198219ec37707ba3f348448026866b0be420a837d065e3f2c024802686572f24555931b17510c9642e8bcc861f127c2fb862903421bf4849856501ca029426d430d8c52362c893817711a2431484943098a8e) (ReplayFast.packedGroup 6 0x2e6c95f8a9682773d74748813b1cb524665718bb116fa1eae2a087aa921f221444788350f8523f647e89ec92132bc456c82e71411241607c930d182123f64d0931b13bd23e62b386fe91af235c0738026824b04944ce898b0302276a1fac3f518d123ce1af8d5691471144013847f033a092a324c115080915be1998331009a20aa1ccc1e703be009a1cac27f1f2d091e1f0839880031144000824700020e547ca89eb13da15bc9dd88a30c92277a451c8a300011926324926c800300048d589390c5617ac228906f08ea0adc25c875d03ce1732000c3950ea20002478c53b131112d67d084b520351d464c685db13d900062f5839525ba4eec32788851f423c444f3901b0ea21d7400048ef8c0e461a383c53b26fd1bfe38386ff0119235e46b802691d7138c06d48e986d60d845be48e1821e2df2329c9290ca50e76005839c876b0cb421283b50db1237e9368a4e91b732845b942e7830a0b9a46bc82b209123562e993509193182406043c386fa0f0a462c5670e61230607a8281066113fe0ec84fe884f231c46888d31f3a215441a84268fcf1d740ec8692857f10cc15f41cd83ae073223fc0e30fcd0e561ca847f27ea18dc7ca845104622ec42a08651110622147ce88591f4229045be875d03722304315906f1272179423a82b703ce043426e8535095a1732460cb9b24da2eda23fc39527ea228c2288247072a18dc7ca8b9b17622edc2a088b8872b22ec1ca92dd1f2a11441188a0915d615044608af10ac218ac5ef85e5053a11d456c80c302ee0f4c1c987330b2a124423f87e89183176c3298885111e3e8441a926d19422b640dc8ad0917b118c92248bba5ba2b8a0eec64308ce3e9411e81dd03c522c62f68f2c872b114412388a325ba22c417c85ef112a2b8c5788ad9087249b439d88cd10321d7423183ed26da33ac1ca880e9173163432848b195b22b8c5688af108ae0d8c45848b58e762b92458c73b1bf51fbe2b086290fdd22ae01385ef1e5a1da4455439586e20e520e6c1cd004d0e56228817703220e54013827501c60cb2269c4b909a522b629d89ea9147447c45148ab8bda009c052929c9147067c53b928f01c6009c0eb88a18bde242244ec0e30182182414e488d8bde225496b81d3225a247485180770c0e009c05c829c910302bc11147ab8c6e1eac5204295852a213c0ab83508037006c00781b690eb29442ed8bc6860b00840b7830490df0aa41f4932a82670ad45c040fd9ad6285c04380fd02650b2e21b82ca8fdb2ff404647e781ea009a242c56509091f2e17f920111951e9e1f091888efb0f7413f837719621b6484490ad05f6065c01346e388c64a12155c2ab012e4bca215c6f10f95042e84b810a826b153c437410b90ea071c4f7842b0dc6042c3f6836914f62b1409a8b68821710ac37181c713de042c3d3877d154e2bcc1568459174a332c3e8c7e51f3a20b43e1c43925864c823d3cbb915262b7c086853f0fd2094c44281bd0fb23e847eb932f225e248c8938415089a0c9c1948bad02ee1ccc5cb92bf1766490499e916c821727bc3d38bb916f22a4c56f810b08b61114095853f1fba3a142a38bac8f4f0d8c5418b8d159a04d609a87d08dc710ac0e389ef0dc62eec1b48ac527ea2da2371c6e30856071c4f78be117760dac3e18b3515e62f0422c863d021a332c3f387a726764c3a3e1c9ef177610ac3be46e3838e27bc371888d0856071c4f787c306c62e349fa8acc8f8710ac4f78bb916f22b7c5208f9d11062ee456f863713de3e5475686508857071c41d89ef11021f0c21587ed06d22daa3f6cbb916aa4b3c549442b88560dac5e58aa9166e1fa44428fd7082a1fb23d7c44d0f5d10ae5dc8a930fd222143ec912f085522365a0836316a922060e3883b13de22044468369177236c4215c42b1759223641d888116d600de23382f908a2225401b850703c608348a18fa4806f07240c880369103071c4f787c38f862eea3f8c43d047d1ec63788e24838f425c0e341a5834a087a0e3cbcb110210e44f781c7278209bc22a41c7910227bc3f8883b038e2aa444e87b0838f071c44681d11f5e4d2c1a5c5070c1e064479041c7838e40343f4834b174e1cec5e3489d95521fa4442888f0fb23e847eb88351246406c2268473071a2e9a3f8cbcb11021fc44f7489588a24d8a448c5390a3922365b58db1178511e61fe8478909b112c1fe905c8f3b1e7442645098c5a3fbc9a590d901ca064410685068857119c96d853f0fd222147d0842b16aa4b349e78a930e6645745cb926d176617e40d092a921421594284442b9f421f642338be10e0a09c4549932f1fae2e5c4919127064e105498d81770e662ecc2fc9241085622a425384a903c6158c0ab9004911719447f98796910321d45dd487d8bee0c3243bc7d91f3521d623e883a80a7128c029486f8f1a1c92427c781204d09be22c8af482cb189c137400582ca001233ac1650ce9063e0b2818e801b0594006479f82ca1e7a3c8c1650f2121360b2887490970594448479d82ca1e72424c2fb041d211e22c84571599211604281488eff17ec3bf48438e764cfa420cf89029109c623382330e0a113417c8c67230633e435c80f902ae36f4138483f83064f5a41ecf8b182520ee84b868c8f7313443678cd48d7f114435f47a580fe0c2624f85f506111a363468bca8eab)) (q (ReplayFast.packedGroup 6 0x116431a8ee50fca3e747d0882d11061e6c4bc898f14d62efc5cf8b61165a4d143a483f704fe10aa05dc8bb1491000645d8aeb017622b400040bb917624242f58a49148206a405d8918948317ac60f89db048e2902456c53f1159290631a8b9f07a610cc480825f0bb62a624edc457170924ae21b825e9213000429d8bb0917714ec00045c798322d62000d2dd0002171c51a8ad108b218dc328888f106a1e6c4428fa1170a2dcc1bb888b20364e4c5a28733079e0f5c6128b128b8f00045be40d59826251c06a80c90de61bd43ce40019176290496e892b000115be53989db14fd000622b8aeb12762b240008a8301de1144553890915b21794315879b09fa092c41986f1033221542b786510c621d742e34aa7a3561c3c5788ab90bb64f544c74a8395d624ec5648a630c6a115c4808ad9089a10e432886ed110a0d7c43b83eb157129ee21b8f8503de4c8245dc8bb25ba4aec5ec8650949703bc6564a41a5ba29144958a089277115c49d4a0d94b630ac5694a05970a21fc5a24a0396b22a5c1c78bb092770d6c49d49db951a4d1480d86f1074526de1e78876931f0d7c648497988ae25e24c5ca1d183227d24bcc35b237925ce0c18b949193154c392415382a608f22bbc4390aed173e31586430b9e03a44764571808205620d4c6430ae206a407480dd0a26054c12e41a98c8615c40d4851702a6144c464496d811e0cca0d4c44f0352090a4b3d3b516f9256e29d89e091933e9420f88c911d90c0e2728302827f04fc72149558ed21dcc2e649518872097a00ec2f90039250e44288779f4221da473c00111ce48aa43bd24910ed1d6625b875890a326a495f898e8eb31d6436a469f8c6a48ea083c851020d04ee74a813b028a04f4719401d85661a7c00e843084fb005413e86f118391a7e1bf82b50d3d07ce0f98ec292730b2448984d88acf159c3424935926e29ca498c3330e420bf4a0741399d263d2c09c8e5c92530bec060491b8ace246a48cc919177d246e3af8bf092332e7c1738a48854b089415284d691d301d403582f091cf1e3c00048bd85f211249268fe891573b2471a8e4303fa391a450ca0d1ca607fc0fe8e36913b1f947ce88798fb23e8444193f0846b08d47f246d184fe351c7e344b58e4600d438a432d961a49b458341e786661aac19641dda64a1bfa0c3c2b303ce43a209bc02708fe0302089c2fb1139039e1ff9332803323a43684001896a039c0898019089a00040c381dd026d0db654b939d182508de42e912e826f04ac09b8e8a81cf08dc0898c6710f2158469f87490bca055c1b6811310f208dc00c844d0002039c95d81dd133227842f9cfd70be5077695d853f0ca21b5c54b40e78bca039c0ee4879822608dc43c8c671a7e055c6c34879846e0be40898c67089a45a469f85eb10e2460c35c8c1d1f7d21c638e92c502e121b60d3844d0e9225723e4c12b11ad12d600c89e6846f00644f38019096a151c29f82368ea329ac42e8924846f4b7411b44b580324b7448c43b5822a245211bc12b1d0a04de086810f15950366268804509b1006600c811318ce0be469f815701b21c1413888bd2305036600c811318ce34fc0ab844d000206e41bb83e1212208dc9c480d881cf12948bd40198032174c00081370226113496e93bb0c9e220c4428f9d01ce03e61bb83e1126d039e4ca8ee5131d006608984b507f2317408983b5096a039c53b80f90256235c00c88aa81cf1c141fc8a77089a074c96b88a126aa068c01380e70add12d61da8113089a1c1496e812b096a1584314874911523c9c43c87c90336235c1bb875d07c2079c1d785cd00aa43a225ad2dd022604dc3a883e10eba4eec32784b511091de6399901a87eb0d7c5e843b582260ed41fa8738876b044c1da886d0eba1d241f0877890db0ed478a81370ea10ed63ae8113042a0ed2405c3f720450ed60898d3f000204dc22683e110da26fc40583b5097201b4873480b9016244c164486d87c2113413f8dcf0d1e0ac4053817120d9202e26c84d70e3a4714198804b20d90ed622680b121e24d7402083b481f3113414580f903460ed23d7c6cf09b1171e2b085c700f642ba1b6c70527b6460c2858720826f04dc1b687af022517765ea8b08826f061c1b68137086e299c3628ad087471ccc3e4436d80024fd45318187848e044e48d89e7123624c449489350746044c442888f106a1f0c4d841138c6a193c24784330ada0c1c2d08933135a239c22c89010bba21b4438880b02261f0c99084710fca0f44772836c8227116431a882d105e3e743ec8f8304ae3e14089818700090e8e49a80011236263c22c8929086624c41d18885111e3e8441a901b26421e6c39983cf12fa1d7469e43a38c6a178c2478651133614e438291e1093e18a43a2873f258a0e8a29ac63509ba14ec29a49358afe24c6000891b11f924ae08a937e9253277c48dc001125224ac48d8a970fd222143ec8bcd264e05dc9038bb0923724a429f80010c6a194444287d9123524ae4948b9a8d8b0d8c36249298a7e17ac000892b25ba24c409b87e9110a1f647da8f85257e30ac0bb8935240e24a4501493592522812499d1e1093a481a498c6350bd64fd43288885111e3e8441a901b0e661d744c98a55125b0f44277492b80024b74495813715b124ae9fa8a5892530fb4407491d895203e428d491b976e) (q (ReplayFast.packedGroup 6 0x12cc14f833b00d10dce5d3890115510db61eb84ee837f160c658416b909231e2065c6f10405031e4198855091d00762068390800f00043d385f10216176496d89e70a8219344438083110a1f641b692a704622d6400e81b90b2e1144118837707c211940038def051a2c943be8dcf0f02162200ed2db0bb215049538b590c9a22147d088831f3a2e6c21f87890de2031c2288fcb01c61ae417c832f08c6080c00e8ae3074e0d3a063c5d925b6150432688851f4210fc3c486f30ab62edc3c392a716b211445be862b0bb21504326888911062164442895911c20ea429a870d096219d42fa892f0186031c065824b0f3e05dc2af8373037e05aa490c37707ba3f341078920805b0fac154802b005a1fd42c192fe8853271460c8998866b420498381b685170be4101884f0e0605c40ab90a484070be4232845104623f2c19786b901c60074218834f02460cd2003c46507c20ddc146844d046637bc0aa919f03b607840de902105720214101817724ce0eb43a484290516001c6584a21a54e2c12501c3330662109417d8281041e0f1a452c4651f4a229412d47a780020aec501824d25b61e9c2ec864f110a3e845104a79823e13b44a288a58c0a13ec28081db049e22940ac804104892886126834317651e9e12692db049a0d0c3d34a038576000416092db0b2e2eec2ec864f110a3e845d989ad88a203bc001cbe5048618142328fa5047a045c001899b808226262a981628f4f19a45aa45cd99f2055a15dc2bb0be22a5a15dc0010be22eec4868445140622143ec8fa11856248c3c38b9b02ee1ccc1f082ba8b2f2b8c5be8023177516565be848780462b8a217c38f16d5008e22d86668003008c0008a48872720b424391bc84b306e4217825880030e4c01180011312061c48c43938046266c1c985610bca4ba457593f513d50e4e0008023133626242448595030e0e4a2cac45915d5061e3ae84630462113c1f0826506ee34fc3d3818721a202340ef8205235e47dc01383af05fe0e721c9c75d004626b44cd8439000226242448aeb16c22e7c48c863707a6158431585e512a224240fa81f1037a0e4c34985cd0e66165c596859506ca09dc2608e4e935b00041a189889337008c2f88bb0931328844c48023135a266c4738a790a1a4b7452e4bf7905a2fd67ce8ece935b26240118a210f764b7447389ad259e2b02510c5f11312239c01189e116a24b3c54747bb886e18dc22c8c030c9e097c3dd83209313000424485f10002008c3ae8aeb17622a7c22c8c0312020c845cf81bd0f4d1d4e13b83671e6d19565108989259a27e2263c1e50ea50a1614282f280474b7401144198aa606ae05681628047008c20c8a08833306ac0cc84c68833008c20c865511ce29144c6887f1451195620c80230002291429d86370ca2222c442888f14523e8441a934527261bc41e7865513fe1f0c9298a3a8be7150444544198046000422f878f1ffa18dc4ff838f0be628a2011c02308322fdc5fa8f8697ef106401188e7110a19ce7d08b78883318dc24784190046239c0008883110a223c7ce8fa1106a09345cb85410eba1e5c5ac93930ce63e0c1b583cf037a4a8c5824bf58a8225a25f4c46320b12f6e38987228047008c4bd4bd582122f52011c8851f42008c20c800116f20d0e231823108a20be4077865503720d0c0f3884f048605c402688b3053106660cc8a7b82320474013467d87d60aa405682f08047106433e800114f618dc3ae8023091d1d2e005801c8047116431b8883110a223c7ce8fa1106a3e0c12b879b037a042434987a7141a427c011874a94f718dc24788851f4208c453d81b917671e5c5ac4a7b910a3e845cd8797087e2d643c486f10ca92836231823108a20be40778655109e079c430412d825a16f2263c46306a64b8415980da883319f420c84c712f622143ec8aca898f18dc2478883111e3e7441a84c71f0610e499081f71765131e44287d90b8d09661f082588833000433e84c712f622145068a630fb230ac58480c3083206e456c4a0d8fb2296c7058a0c898f18dc3ae848f08c6220c442888f1f3a1f6441a8bdb08b23e0c3cd81bd14f6131c5464bdb8fb22a5c6158fd7089a2e6a2e3c5c7152d2ece31b864f110622147ce87d9176611147dd8c1903de3e0c5ac4bd58e160ea2330c4450cc117ce22485f297a730ac60c8b4e97831e5c53f410582be058401f81048d4b1e5c37b80d70d492ece2d48a7e8003000433ec5eb0cf91f7e11487df2579165e4c2920b0b2d19f63ae83e70cf92e9608792c8972f1e5c4e64b8181a24e3a5bcc79715912d0631a885d091d2cf62ed8af096771e5c5a24ad395a62822579c70319e125b61e383c9084a0df41bf82b1055e05c44b6474b8f2e2bea148c74b035e0a42569ca630dce2b62566cee514c52b2e5648c1914c52a9e4b589a101ae273254cca351dca28224bdc635091d1eee0f787ba92b714fc4ad4137905604da3bec4510ef9120631484808d3f0f4c4bd43a98a761a7a1cec3a9073921be231886e95070ffc7fc468b8f1e1a2a3bfc78d0efd0b6623282d88ab7175c2ad4a4191ce042a147c06b051d258e17c87f484cb118c132427d826209f2483c445120d242622c8962917711149f9426783d6099a12cc44d04b1197e31d865e8857115c22c8ad08177115c4ea40019176000405d8b851212) (ReplayFast.packedGroup 6 0x1cec2c0455f888a23ea2aed00f093a1bc41e78218893b09fc7e386d1093a1b6229bd09714a514ae20b82ff1a2d14062278c6f032e13e6127824889e341c4922935f117913ae0c78e78896745cc93044218512003c17c84210512265c43344b193ee28fc0c58a36895f28a41c789fe831f063c06880cf13e5063e4be80d71305059e0b3818e885f02141b08652882312bc258879c86271ccc0b542bb857608c4001800106262f0c4868883110a223c7ce8fa1106a21ec80d8aeb0e661194208844f07c20ddc0b59267248e0ebc5b0839d12f21f2c5c2441180060aec5cf891907a61e6c0d9847313b627ac145836916c10c4e0018bb105761e3c795878f0576112c000800317862bac01183e7227e2e1215dc2bb0006000454f87bb17862434442888f0fb23e8441a8b0918562bac5cf934520622d84189897908e62e141eb802d165910364c2861c8803084438f41b389f6140408b81b309d6036c20a80e9049e083c92a43ad8e764d02145c46508a208cc145416b889a08cc23283e106ee499c92383af1bde0a341ce815502d50e9e49d8ac4853f0f74933420388ae1e6a0f7c4010e5501a631b8bd9091d001e08a8eae800707bc0038003000204c4085854110be223c41a836d110a3e842ec86330cbe01a4118829f08c6080c1bb844f21a22de41d383cf1442248417f8be9001608141d74203853e07bc0038003000204c4085854110be223c41a836d0cbe080c1d683d3081700b458e43ad800e000c00081310216150432f885f111e20d40f78203053e0db41d3c47306e70da41d342039592080c56c429f83de001c00080030262042c2a0885f111e20d44428fa119422cea137cb1312f22c12101c3d306d211ca0f7c00700060004098810b0a82217c447883506da22147d0888310b2197c03481ef04de25c4101426f9572258c5ea932883df01a4228800700060004098810b0a82217c447883506da221443181ef17be328458980d5171507be0038001000604c4085854110be223c41a81ef07a6236a0f7c0070002000c098810b0a82217c447883506da11cc1b18b731626176434f8b8b07d617d477b417988561e6a063c43508662d3a001c069000e00040018179018e07bc31985d90c9e220c4428f9d1f4221ec5cb826f16f107be4f78b6b0c6a09bc0f7883310aa2f7c5358bc684df047c27684fb128a181430881db05c208b20f7c26f237a0d9433e8b36818f000c06386330bb2193c4418885111e3e747d0883510f605fc0f789cd12f227520f7c4fb06ee2cec4bc898f160a406c1ee8fcd0e66232c08b88a4818f031c5b541798002001c034800302f218cc2ec864f110622144478f9d1f4220d443d81ef053e27544d889df139a148c163c02d137d0a7e14f8a7916f10a7e59d81ef88ae25e43cd8b4e82ff2b244bc8ad082f3000c5b580c98c6a19a2063c93b171d000e22880c70c6617643278883110a223c7ce8863106a21ec00180c913622f7c4f680d5137e263c3fd89d481ab0ddc1ee827f075a46e461240c984621c3c06581b90191032e0778451223e0a7412184fb0c16065c4158cb081932b444c78ab88007031c31985d90c9e220c7ce887b110a3e8400183431362277c21980cb0f11000e06386330bb2193c4418f9d10f6223c41a800313be02ec3cd400380061e6c22b93790d3e2e2a001c0ef08a2000c56c40c793de03bc31a80c9018e2e9c6568bc714d6223c41a870f166e263c1a18b8e81932084137811f1419031e063879a80d3001c000806902621504085885f110a1f647da80c902622a9c081896f14fd0326098810b0a82217c44287d91f6a223c41a836d14e6220c42c85d90c6603245438373053d03264b1932902124c72034c001000e035416386330bb2193c4428fa11782001c00080d5058e18cc2ec864f110a1f6460c89cd000e10dc31985d90c9e22143ec823f01923e140bf817902ee30644a0917d18562f4c11488831f3a21ec5658fa10a56406c3c487330de61bd427884f91e7a15740348b4503de0f5c1d3c02d160907be1bb83e1005a0ec41d98417130a1d847b5871b1ed101a631985d90c9e22147d0901b111e20d442a888308ae1f5423781f903de01a2163c42f1551035606a82c70c66176432788831f3a21ec1b988851f420ddc1d38a63150e300421c87890de21ae21d3c6330bb2193c81888848723113417c853718010dce1bb864f111e20d44c78457110a3e841c183070ade193c44287d9089a10dc7c2825f02ee0f3c1d6827f12690b1e1bb89ef15521eec57a82c7171e300408f8c0a858f14ec1bb844d058e2f1c1f08749126e3094417898f166d03561b986330bb2193c44287d9074e14ec14f86330bb2193c44287d90722220c7ce887b0c8e2b4c08f8963182a0f5c06a43a793be30ac4d040d58c661764327888f106a118c17c88870106220c42c811f0f6e0d3c38586cd0566400406a8a8d0f361a7c26e853308162a9479e85ad040e154c2fa807f09b1035631985d90c9e22147d087d9110621641148c2b1f0a253c0bc84dd0a663cf425884af0aba03521c8cb7318562a1a1b9cba715522d04615429f88ae0dcc31985d90c9e220c442888f10aa1f647d088350f362a344a78229086e3e1411f917d08de11c40bc817f03f207bc064901b0f121bcc37a84f11e7a1574034c73d116e212c3d687910822)))) (q (q (ReplayFast.packedGroup 6 0x114c240835b06be0c1457d44818c6a10dc22b8c0908e237ec2e9882f11761ccc3ec823f1746030c240441f8a9a03cc9568a3684df046c20f826f0236115c96e8a8d14762e9c7ca86330bb210e45a7835b0b1d09be08d826f083f0aec51d426f8236107c137843714762e9c48688850fb23e8411f934501864b9a20fc11b0afe09be31a8a3b0ea22e8a0d1c7d91f42196a08dc26f0112046c1fb81a3094e0aec4fa8a2d17be107c06585a91439129e0d182bb145a28c411c84a7083e22bc44287d92062262a253c749071e05ac50e41a38346000208dc08907ee046a24ec0ab23dd046e044826f0236018c543411b84de0224123854d0236107c2cc88850fb23e145c581831469046e21b866f0b3222143ec8fa1047e030c19f811b067e18a423293450de238043d681e104c5046e21b8599110a1f6411f80c31f4218a408d89710f31107e20f85d90bb62e1a0cdd133033605cc4544435831a360c0aa441f945e1754518441d894e46721fbc46506ee4b641ef81d11df213ec3bf43958a920c3219fc1db226509fe21a835b234509be137825d04de022413f833f0576032c4ff433f9f2a27fc1238aa9121a0cfc442427f84de115c0448239083a000415d8a4914a218cc165835f14360fdc13f8395093a1a3c20f8d470db203ac0a8825b0e923f9a165c4370596242c27b86ec883b09bc20e808889d318d43a8441d889a48c420f82fd083a1c5436486cd104910762a69150876f17d41f741a38bde068a137c089076e09bc10bcfb7251e03a406e821684df02241db845708721074274863514fe2d844bd853b110a223c37687d9106a0d7c7c2826f02ee2a0a274c9791066215427486fd92f62a7a274c35b08ae2f440bb863507f2163c2e985b0883b02241db84570e4e18d453f854d083a193c604888506be1f645828887161110762e981a316d617542748b66834710740d186fc8e4f02241db843908ae0d6c31a8dfb07f2163c37687330ba614e405591ef1a7a020411146fd883a074c04e821c876f02241db844f0eca0aec51482bb127629221dbc08908720edc37e8a7f0a9a115c1ad8dfb121618d42c787330de2174c63a939a8dfb0aec4fc893b13e50ede21c83b7057628a44a98a48876f153437e8a290a9a1bf431a84570ea22d9c3a486290e4e0d7c58283f7076e19bc32788850fb23e847c28b09268a11941bb817701861bc484490251c021eb430b81db11b51c9e5e8817712ed1bf622b835b12f22f4441781770fb22c2406186fd0c6a37ec48588bb0b1e1ccc3788a4f0ba640f237ec97910662154486845706b62f440c18177048e1c9c5e3465b8d824d120ddd1c720e902260dd88cb16e6022412ec44d07f208cc23283770cb60a346f7815481132754123810b0c6628145a2915d150e4b4469c85d50de202245c541bb8376290412e86fd13bd21b63ab92f68dfb0d8c319845708721e546fd890b0b1e14e42a087330de2174c2ea8ba318ea2e7a12ec6fd119606ec1fc825d089a29044d0886d13da250c9f146fd83761bf4520425d833e4a3c63780f501c61814106825d24f6086a37ec45706c614fc3ca41bb8dfa277c37e88cb016a11a49cc89cd127627ac22b8dfb0e6610e4238883310aa20bc3ec89a117a218d40bb81bb12ee27b2362ca670d890cfe19f816a9197232c51a86fd1319232e55389d5154e2dcc15d864707c20ddc123868d121a1764442888f0fb2218c7d08835268a406c1b686f10e6605ac5a28b13257a42245438bdf089e368c316891111962e2c933848309c615640bb90530a3d2b2e21c93b30b1d2a9e55389df08ae10e432382470d1a18cc48685d9110a163c7d0835b20361ccc0b589cc954f191c650883310aa243496e868c8d2315343484a378a9a03cc3828c0d17ad15c684c8047808e15c2510c54d01e2057a4edc0a903a219e610d8191033a1452182c02d07d6119411980a91f5e074493e86130436013428a829b0cf20c124c1c553246d25f62a991ee901f179c407496f8a9a4dc24accf2922c64814164494183964c1a49bc5f907da08823c2c4970b9d0b4e23282d286331e1418c4935882a443a497cea31d2e07d471a49199a664efa47dc0a1012a009a384c6a725561c2246dc1750a26098a45ec0eb199122de1589124883b4b5c53b8512842f08343038605047a097420e811b0a26085c0ba488781864ab2433c55302c1215e10d80a9244d212e1f68ef88c3f0f4430f484982324b82410c37d032a4952402cce102b91fd62a6879e8f970d941ad8b1082b30aa408f84fb128a1fd40ed82ff004e027c0ac804905dd1eb607687988f3f119427d825b0f3e057a3d3c0a91f611c7e1f6871e8f3f076c076479d8aba02323ccc51b0a3a12a427180268f2302a497a477f822e02a4326821a8a2f03bc2898517039e04da3bec19d04891cf61f6852f04451c7e0ec85ef04451c362fc86d1a5520684297821e85d70aa46e9896307d20baa33ac5f90b61197e1e88ee08ca7024401342eb823a046417580268c9b064c0d180268c3b06f4863460b87d24bfa135cb5701ae2a52134c26904d6208a207c445088627ca006c79900190c7626e86f706d2034464d91a910ae103c402831c8b2f18e49524589903e0f620a9c64302a5160e37881348abb118c15483eb02aa4caa1d2c7330efd0e562ae83a50729160638187248adf) (ReplayFast.packedGroup 6 0x42c5738961061a07ac1fc84f715360abc5ae844d0c0221dc594851b905e40ea157c4370c6e115c4bc8393105e22ec7ce87d9055e3e0a27bc30d11b213cc5ae43ab95be01a45d6431f918e233c411880106e2365c18f430d8576291a0ebc09707ce006418681d709ee0eaa1edc9cd273224f21d5c00107b60eac47386010a36145e22b857314c610dc238835f15710eae00083db0756146c2b9817e87b70f6c47383ab939e1f54339882e861b075c0348ae283af2ec457580010a2e146c18683ab0c02129c54f863703ad146e1fc8749034e02ac2a983851a7a17149d345178c6e10e44a688e70a2d0c3631b800107b60c3421c894d0a2f2be46ab44a791e62c9a240c4450c6e2454190864f10ba059a186c8d914810bee49583cf085d025e1f382fb012e042c5dd854d0902186432485d3061a2aa2240c4810c6e3b9455480e5178d12062a68647089e368c8ae85c101e2065c32485d309021c14918900f105632a435180951271120631b8ee51aae3e741ad888316c629ac51241d79dca0396222889c812f025c2408d3f05f60f9c0728a770fde075c1d5c4390c6e3b946ab87e51f3a0d6c3ec8fa1110629fc9f88b6681cb12041f382fb0032145c2fe84a6812f0eac6d1862d2356113c24082fb07ce19242e984a714ee0fe41ed819f0496039424181cd0442025c4da8d56894f19246ab835b0b490eae1d58a4089030f9c17d84a71a7e146c53b87ef176e14bc0ebc44d14821c1491880f3117a2bcc415854d05fa075c2f484808a5f18dc7728b59152e1f947ce844310f1146e52285fd08b60ed45db44a787ce368c316844f0a5e46ac5db8a450bb6001a17dc01915ea17f400c83e715c6146c25385af05f629dc1fc85730c1205fa2b9caf1105a3e7431a88bb15990bee2a6801905f60f9c00c857312f220b47ce858a8c131134382923101e62bcc5fc882b05fa17a445845af95c6146c253854d0c6a193c447883502fe0bee226923101e60bea253c8e7094d162e59e8a988ae728042ed8ac28a37018c28d43ab81e2113c2e0870524622bcc19882fd195217ac1d585e90ef5146e6d1862d089e2b8c47393810faa20cc42a851b0a5f29dc1fc85ef033e092c0728483039a0264110451b8b321fa476d4517889a290491880f30a9a0bee17d815f246a058a0e2c1c5104513de08a8706896f030c13f43b58bb60ed2253c9b114c63e445644477918e23447ce8f8f04aa187449143e781122dca1ecc0f3146e0ffc3d0875d03b233ac20a896c84e702ac5074089811211f404483d9089a2df423b827306ee2fcc5c542738c6e11341fc84a711b21804543827310ee174c2ea88850ca214e41f38b0f015624e2253c43907f229042ea93e306ee09cc84d88851f42406c3998c25185e29941b58994890317bc96088ef225a147425b86fe885f11344a1864e87b3022423b83d9202a17e432c8985101610bc24043d988ee02245be84a707ce0f645c544f586ee113c0cf928f0a5e215a1eccb45011207ac5c783bb88b210e431b822b0baa4f8c84d89510642220c442836503863e841ec901b268a207c39a830b0775129e23b848196fa4fd44ea447780322b42229c80b085f0b0c05483c125e10fce2b993ce87cf0fe42f7875d03b21ce4054912924f90f6e2f7858a855f059c12b4273889a116431b864f125626dc442416780be059c7dd408996e63e6451a801901122b445be87bb150d02265ef80890bb62e2a044c2bb1f2a2b4431b82bb0c9e22147d08b7d08b20c840de84050212199c31683e108724d1480d909b0de21ccc488808901e2153428e815d09c623ea044c3e117be18b44da810b188e43a4157822c803317c400c808916f9054e3618eca809f013c0a9425d8a8e178c1f7420ba102006c882402b85da00ac9b24019811200645cd83e70032022483e8b9a80eb01d496941a98bd6082a065c27323e102d6609894701861ec200cc01907ee11dc044801904ba02d44f3889716b102d623b80b5152d0066044801907b611dc1f989f717be018c51e86470352192c06585a9143d0fce15d8063152d0f6e00c808908ee291415d84770c8e2a5c1ed82470d190f6e4f385d907b61c1407d88e1201e14fc2178b2487b724344428fa110c61764316844f16b2259c22187890de20f6c0618cad0496151c5db81770a36156482943db8a7e2e92182c62d21b213d4124401980320224182847714890c1615d84770c6a1d445db854d0cde08de2a684450c6a193c4428fa1076d0066044801905760f6c15d87e9046e292200cc01906090f6e23b8986860b18d4323898d13ce1d4422389ed04de24342fe868c84df03e444240198c6a225c29f810f0fd2221444487d91f421f0418283db14821c1423b85d900322c947f5826e87b72d6422287511826248c3c4878708c2111c1f98b67018605dc378873320d6238a182ca29148a1c141ed925282d71d240b5426f888a22bc4428fa10f0e1ccc3ec892302ee4fbc2d78bb6823717642ea8a4e8113022408d8b7281130c14137811b0112114c2538635151a2e7c5d384810a762d3c95385770ba617541e786d1174512762a9849c894f0dbc54644818b762f9444a81910c12145a229c089023609bc18292dd08a60d7c58e80a9058644244be44538c6a115c9dc853b173d0c16044826f099a046c54684690236022413784cd083e)) (q (ReplayFast.packedGroup 6 0x4ee1c1805d0276063c2e983e101b3099406c85470ef61d5c0c6831f0e41063e09d85d30706065c02e413b8706017401882a10276066c5ef856d031e28220cdc38300ba00c4150819b0276078e5048a4f148a29441dd8a28833704ec1c1805d054200c40c3840f141218dc32788850fb23e843c489ff148a28a422c86c10b1d063e52288f713fe1164240413b870601740c785d30bb204ec0c3844f0462042c231837707c20364078854d21a210d43bd413b8276063c2ed85d90ba60e0c02e81e30f76066c0cb8aa083c700c42ec85db0ba60e0c02e823703371d240cd85fd021603840f142378ba6065c576413b831e04ec1c1805d06022f7c11b43018276063c2ec838300ba2a5c11b82dd92662eea11bc5d30c8e192c0cbc3e101b244820c7c38300ba065c31b818f0f7611644a8840506420f3c1eb8109037a08dc8ad921112be084a11bc377267a29ca0c7c1970c6e04ec1c1805d0c9e220c434823717be456c2278231176e0f840c380d908c6063c5dd82ff0382084c40482b30e9e209211bc1970c6e04ec16e8b59152e4b4411b89e685bb2a5c3a88bb6832f00c4180915b032e2f7c6d18af10b3200c4564844f04620e0c02e8883110a21a47d093cf0e66118c1bb83e1030e063c57a82ff05ba009a180c13b00620c045718a63159210e431a864f25a222144d88fa10a9a0eda180c03114c613a457842dd856649dc41281bd0f8d0a463f183ee82ff298c4d892bd159104660bf8a4680a7038447d854902ba0474029802681c30bfc08c84e301c203020f1c54911f605840b1811d01d906be2a48ef0831f0ddc5f4800b075d04ee1c182a100b9036613287470e820814216810102ae4682018c38300ba00c411981b880630f84018813b05760e0c02e8749035e047c8bf8635075632b432a80d909d6063c38e871b1ce639c47348e6b1cea310c16e91d0835f0e0c02e81e3128a0ddc1c1805d240200c419f874908ce06bc01382ff069e0f042fa9022835f0a442a1834f06aa0f040d741e3806204ec15d838300ba1d241bb8bdf005a4804081852f1c5626320d7c37b02ad04ee1f0838300ba00c43a4846706ee099419f813b03c63e94307850708ce083c17f84e325c20d3c38883c117e21ddc080816d0e36107209dc629095206bc09d859d0ac6040216dd29511090abe24f854909a104ee25481af23a6490206cc2bb085d00c61c1805d0062036427b863500720aec0914039857600e451441238a762922065c7690e4900c61c1805d005a00c201cc2bb11162922018c0d905760eac1f0813b00620e0c02e84670a5e048c157917880630f8406c80010706017415d846700720eac09d803106020b6c50d8e5100c900c61c1805d00620aec18080ca8063048c090844d0ff64e9480b80310721032e1c1805d22fe15cc275844f234e032a275c001021618cc15d84ea8ae70aec1d58001021618cc38e8a290fee32c4227888b0ca90c061a282c9143504ee06c838300ba0aec1198733027606e4514413b8002042c3198651110a3e849e7403981b20aec1d580d9060200e4000838300ba042c31982bb08ce04ec1578355069e1c5c88484d5238a01947cb858b14150abe2a182ae807303641c1805d08ce0c0401c82af06aa0d3c38d838300ba119c3bb83c104b50abe1c1805d08ce109420b82f905fe0abc2b9458b8576222c5094573a496096a01cc38300ba0c0415d84670a86474c1aa871b00722632180c38300ba119c3a3874102ae0d54180820485b7404487d413b827639847ae90371ee10b3e88482c884e30e0424340d98706017406c81a9823e1fd206cc38300ba00b41f0838300ba15cc0d4810b0c6603641c1805d04e2119c77f8ef5059e39348df8547090e2394614874109260eca167c64705b61a8c32788850a8e1f647878145059d06a60d480d9870601742b980d88a37181c92d40d987060174123837707c24804132900104e2146c2a380d91c7a261426a451b8a8e162c06cc0b101b21db428d458b821618cc32386a30c9e22143ec82cf0b161bbc8458cfc859f26cc4dd8991059e26022c5c58b0ee64b8a2c5c54725c648a467e457386ee119c119844f100e0a168688204813f027c14240cb889e048409182130195150e2128417248d14be058851ba6ba4232275c3ab020613ac32a44f788ce08cc17c8c67089a17343db42af92420ddc2279201055d121e2a38bdb020221ca217c1030caa063c73743f5808647521d5c53f11e10e9e03780b0863f35240ab42af842647c20bfc31f13f50356109824280bb3e640bf80d500060f9c1d3805d0e920ddc1f08bdf055e1134612926702ee115c4ff83f514350abe47b8a29055e27fa02ec11b00ba115c319872f12a20d7c1ad83cf131a286c514842f0e1e27fa1d3c0d507470064504417f948a035600183e70032008c24384570bb20aec31980d517be2434442888f1f4220d44c7817f0e0a0bec80d83a314a9035624384570bb20aec319890d110a223c3ec8863106a263c0bf8f9501aa0bec52f40d5889a462c06a8a5482ff05fc243431f871e2892186d2830215075e3cb84430dee0c7a048c16102be024407640039f32000a04bc9070a85000e1f38019012e075c08583ab061a01a400183f9074e298449d8ac5089a180443b851b15690e9e46c83a68007000c503430d80320f9c04b81d70756) (q (ReplayFast.packedGroup 6 0x49e41c488cf063214e440086f1096e14720e7c0f913a907267d781d10695054e05d81531f5e13ec23283ed0c0a276c77c841506fa13e20a9c4ed128a047c3028611039e072412782e10efa009a072c3ed241102ee07280bb02a6070e9678b6682a702ec0a989ec81cb2a9405dc15301ca02ec00381c30fb222149f1931b173624fc5d340bb81ca054c1328019257e1f64442818b0fd211a405d939917a109960728153000e070c13287d9105e22143f493e30216273429184c7137d099600389df259e2d3a0e1d2bf13be4af45a740e584ca070c00c81530c6a2a5c49f80e50f4509960e1821b003210cc23481530c6a268453a84548437115c54341c38a4a18d40a980e50c9e22147d0800724da2a320a9c0170032099421e8faf03a2119431881c307ca02742e9864f110a1f647dd8177043602a40a9409d88ca02720e1cfaf0c62099400b81c317162d9c5db835b08ae30245e885d302ee0fb42d84265954a070e00b81c3263600620e1c1c303af4b7455441c3802e00640d3c58d27c505fe00b801882234b7408540f98a7e016a072c5d5021502760e887a704463be404e837d0a29034e2ea881c8123069c33a405f89ce35fa006c0e1012204740769273004d001e0698339001a001c1c1803100be000c00c808901ca174c1bd85d515e10396319864f111e20d44bc8ae281a70e0c02f8019000e0034018800301a6113c0cf811127c62f7c57840d38706017c00c80070672003400180890062034c2ea828515ba26bc7c88a5e81a718cc32788850fb205fa006c0070706017c00c8ac8800f039419c8383006200340cf844f00be000c04480070baa034c0a080f881a70bd40cf844f08b608ac1fc8749202a32b413a80c304fe075c06940f98baa00c44f686eb01f21f92088c88501f33e841f940e58706017c00180f9001a16845ef80e481f30e0c018800d033e113c02f808908b60fe49de8321037a2734947885701ba03a413283790ca5003607c838300be022422d8003006207ac19c800d0ba617540888443152e0d6c9fb893b121637ec29c8aa507962a7a088c38300be000c2ea808908b618cc01881eb088a0e3c13491270e660dd401880d3976e34d45d8400d8c66193c447883512f22a5c319864f110a3e843ec888308b60c840e1891502220bd42228c130602034c893873500190dee2298bdc86eb25e43fe82a081f30e0c02f80310006168407c828501c903e607c838300be02243248b5881f30ddc1c1803100be000c2d0844717e603e407288ae81f3111c44280f914fd0ce623e8030800f0e0c02f800701110c2e5ad87ab13910c06222816684ff25e447f827e84d3231c4688f9d1f1e09a2150c4590c6e0e4c0b3890284d309540b3cf9d0456095c134816680bf00c402f8285a6722f72132c2250436174c9c8405f80be05a401841938326279a11bc9eb115a222a0c9c5f3176106269fa89cc82d3067c227823106ee118c142895c82830f7c27a40e596ce17545b5405f8282017c564805f14fe017c5b38189070600c40f5805f02d2001422c863701ca175406c8257110a0424328853900622dac53b80ab23de123c0ae84b901da2d820c4c383006207ac180805f02d200144e485d5075505a6018928b16b1036622287d91f42419c7dd400588b2111431b822b0c9e101419088850fb23e8419c8fbb047e059c3c38789031202cc34e8575000a204445384df09ba1be202fc14102d2298c0b480d90326166401883f9071e11040a088850fb23e849e693b7046e1e2406181770e661bc41d9805f15d5064e0b48301028226c20b4c0d9070600c40f5822b0c6e193c44188851f3a3e840c98443279e1e249458a9708b2426c4a88f8306ca0c2c411872902d20dd42c4419381b218dc32788851f421f640188441279a4edc60c80c302ee4f3c3c487330de21b0484d819325160fe41d98bb100bf15343c8920e801b18dc3278885110608ac19089150672208c02f800c8327036422086370c9e22143ec8fa10f121b0484d83010542279a06cc1410326036453141c58cd2297206cc19302822bc41c785d30baa00c41fc81c501b22b9a0e2c37b0061064e1808193038a267401883f90ba602ac2a9837b09b20ddc1329177200107160c986370ba60c042ea81c5081e00c41fc85d30156154c26d837b083a4f4c8e2893d05e60d94537441d87f20362207c5d500620dec08541c5854200c44cc8a9314ee02ac4be84b9081e19a454741938602174c0e289ed083a18dc22c83931f3a095c0848f83037a0e3c01883f90aa602ac110815d02ee064c5e88bbf06ca03b41558b32883b0a845db43af815634f423b9270838b0e0c01883f90c6e08ac2e981eb0baa039445d83af083a11641c98f83237a095c02f81c5015611da20ec2a106f62eea207c0e125c6009a1d7c03107570dec4f741c58882449c4a3873506160712180c30107564fd41508b5887574b3c18082a107234fd454b4301860205049678a6286f71d7427f431f8c6a4b42180c14115910b361b4909a846f449c9e78a5683c72e049bd8ac0828300c41bb81d102820f7c8bb8faf25b2183c090864d043e086c0ba850700861d8a0cdc5c71761065e21489e082773d0c72c82cd1ec500c6018838304b20172018c03102760aec5ef84af149100c609d82bb000200c41c1805d0542078a0c7c11b10e9) (ReplayFast.packedGroup 6 0x3e0c12b932108e206f408483cf07a209a40d085f920364d143998387071a0e2c379859b1052255c05b833b05ee1b847554269a4da0c2c13442a1800e4fd44e14273a7ea271a134cb0125fe2cfa110c0ab0e3d078e0c485ff0156154c39e816283a7068c0e9401d803a0c5a0d1c0c90312068c0f18dc90e6609a405d819b15d611646fd836504421f9c59641e383362efc003819b173e09a405d819b15d649b421381e284d3068c0c48269033602ec5758273177e116400380ab1306255c93e8b2d0e760d946fd4273800e2e7a134c1a10bce30fc872804b01ba07341cf4237879e4bfa110c369273d068e0d180bb0336143443f8aea8347068c11081e3833627ac1ed893d06ca078a110c0bb1361068e0d181c50311068e05d93c10336068c11086691785088633481eb04422efa0d1c0bb0336001c0d1823712f62b9a11bd3e315e107161f6870c834722147d08797203622d456a419b8312068c003819b13ce1fa44428fa1173649b41878bb68347068c1878188834707143f481c5034602ec4418f9d1d9e22147d08007157a49b456141c58346066c4e641a3834614340e24221834e0eea0e2c19b03120714003819b13be068c22c873b1bf60d949cc81e3993a26fa0e2c30f13d9068e05d81890336068c0e2830f15e1071629f800715b218d445c41a38176001c4d481a3061e26ba0d1d26d11a620d44bc85230442269a0cdc18901e209ca0c4c189033607140c483e5034507160d181c5000e06240d181cf976e4c6c5cd41c58a9a21f20d1ca970313062408481c5039e18dc22c82571f3a0e4c0e281cf0c6e0624084845904ae3e744168e630fca1f647c2817727ea068c00389c307a22a0c4d941cf8176068c0e281e30346062405d812b034602ec0e789a514ce073c05d81a3134a001c55e8c9d125a2ab20e7c1a3038a02ec00381cf105e20cc3ec88551f0a2c2495e885102ee030c4d786350c9e19442e982e0839f02ec0d181c50312042400381cf0a4602ec9678221993a268a0e7c4371352033495e848b06d21d343e787dd0812200418b82d5193a2aba0d1c1c50312042400381cf0c6e11649bf82570fca3e74416822103461f0c29d8b488347116421b81a308e1088631b810908b2095c3f287d91f0a05dc2028f9d105a2c2406182210f86001c1a580d91695088622c84370c6e042412b8f9d105a11c40d187e4839f074c05d81c5039e08845758953079508860e980bb067218d41bd822106ea20ba110c5230a7619f455941cf839e07120e9c0bb1591073e0e780bb02a6074a0e5c1cb1041073e05d8220838b073c0c481c5021218dc22c82571f3a220c37e41c5839e02ec31a81c4839f06240848237039e18dc22c82571f3a20b453f8be7134108de0c482370c6e042422c82571f3a20b41348a7f12f22a1a134c10914fe18dc22c82571f3a20b48de83650f2229ca11bc0bb000e29640a98268832f15041924189831202ec0d6823712b618d41508651110a1f641ef8196846f02ec0d681890722078c9fa8637063208dc1c489c6846f4fd431b82368633001c4e189d90a760c620f1c3f303c617721f9c635134a25a41bd439194c60e444d04301860219420c4c0bb035a062415083e593ce0f7e9678b5885c314e497242a193320e4452d4189817606b4150818915910a861ef83e5035a0fcc0f585f9054218dc48782e0854315b431b84370db6194442e82a087e74fd400388fc87cb0f7c96780bb035a26c21efca7f039e14340d689a08337066c5a08bb087971a9455d41c5838a295a1d5c97b15a90e26487897a86f7194444283758fb230645754221800e2b620eac3ed03aa08821a5c5f70a510ce60038abd071e2b52142cee507cd09a605d81cf03a74c6c57841cf8176298a07ec3ed26da118c4a08026817702ec07e82690216190c0e9875d216103f605d80fd034217e40e740fd850a09a407e88ac863b26842a08a9e850b0c7414280fd0c6609a400389cd16c22d3c192c3250ca10c7653f82858c660a1496680fd04d2194444287d9183227aa18cd2cd13b2275c06b92cb16110a1607e8633050a17cc54f428584d2268207ec2850a7e0c643198651110a3e8405d826901fa251a18cca7f050a14fc05d8269050a001c18c843b0c6619444428fa10f1203f637880fc863318cc9668a8c850b02ec1348284860317e436d40fd8bee03f2142c6290c6626842fc828505c31b6c32842858bf222142af860f1f5d09fe75f8f590b4e3d520cac507032a087a07cc45701f109a605d85f9013b005c04e426589122e9a04ec3ed0139054e2fc80ab094103e61ad8c088177054c05d8265003203e45b38b8b087e0d7431a853f08f21a5c5db415381f2054c4f64265817607267d781d107da0724302819d26a609120e7c3ed268d03e60a980f9039e099449f85251762279c5ac929316f9099607c81530216175431988ad00b6001c5a785a9173d073e0a9811101f2054c2ac85d50c6622b402d88ad000e277c5a7831d173d03e60a980bb0c5a03e449f92d703a64b5429285ef2662104c124848326aa01dc1ff895527cd03e6003810b0c6a17540e780f90c6a042c2ea80190ab218b402d92790a7e05dc86c89e681f314244f380f91735073e08585590baa18d49a5862d000e11a40638faf0392184400c81cf08ae2b2c9cc89cd0b6e0bd4936873b00b6))))) (q (q (q (ReplayFast.packedGroup 6 0x48e5f0838307a61f342398ac906ca03e455c41198bb218cc327888f106a05e42ca40d380b602440d980d30f36115c5c54115887e02042ec86330c9e22147d087890de20454059878f119102ce5bf80b2822b10fc04085d90c66193c4428fa10f121bc402d854d20fe02042ec86330c9e223c41a8b7f00b604540458a9714fe148c0168a72822b2a5c10d879a820f23ec18440d380b64a0c0d98bb681672a5c3e68a62810317c40128031147600945228081004a00c4319805b086602cc0698be1141228a407c830b14360d9413b861f07a23cdc3b987691e5e242207ccbe105520fac176802b12ae0a9a069c0250062016c0d38a09149e28d406984f31451034e078854d0e0a2f5c51b91811a6e114430682830f42164c21282fd22a209a414b8827260902ce040805b0a9a18cc01281a7141227fc527866f0715022e08f896306f5020602d854d0102022a048c11f1441022e02d81a900b6153431985a1004a022c0488a45146a27fc07c866f031d02460128a2881170094018805b0a9a03cc382890502be38043d0851303b608f2040c05b0eca105c20985b902ee03c401280d30102412412d815b0082083a040c497149d016e02d82c100b609cc0128a4913fe0e3c3448a2880d304549be405b804a09cc0348a45004a09cc02d8a49010228a449e83650cfa286a040c02504e6016c0188a3b14920d0c1c489fe80d3009402d8273149201a451a405b8be2022c04082f7010206cc02d40818102022e1398025141102261e5897a810300941398081011200c451d4089811200940008273023218cc0918038811300943db870b087e09cc4ff8123000209cc31a8651110622145248a5111ee21643ec8fa109ba0ea411f8fbb0f12449c29980b3006605ec37986f50e6e1042040c02504e60e8c0128273010225ec5244081946a29140bf89fe80b7009413983a3010200941398a49004a09cc31a80890a76016a044c0250002063a02dc05b254e288a040c02500ba16ec0778be50c0a0094232823d13364202012c47d016e022417580ab0102024431b81070aa6260c4be8491095a2ec4330853b09ba2164012808b0a65022604480b70a92095a044c08107220242040c0b701120bac05b808905f2054c055898307ee02dc04480ab012217fc0838459043a0f3c31b81670ca2054c29c897d0842260c8e28647047218bc1d784770d9e02049a283850de24ddc35c8721066204b48004167910622147ce87d91f063e140de81770709001644287d91f0a220c7ce8f831f42116421b86370796449c002857b02cd001622c83cb000902260a98091016e02240f1853904af02ac079870512fa05743908077227a168400183d883c7041c31b8651110622144478f9d0fb220d47c18f851cc606f40bb83cf0709022622c8107086e02dc142853907be02ac2ff839f06ae078c12b80030112175429d84a684af02dc12b83bb07cd095e22c8637020e095c1c6832c86af0d5c17984db050212aa142c1070c6e19444418f9d121e0a121c2c0ab1c35054e0a98091070a14e41ed80b682a7054c2d080b700060f6404885f901560e1429c83df03c60f941d5838482a7054c04883850a720f7c055897d22120b0c16483aa87bf116408384370c6e0f3c9be92b527890eae29d8b2c870b18dc0838651110622144478f9d0fb220d47c18f851cc606f40bb83cf0709024605b809107560bae175837a8757041c05b8091002e18d417c80ab13060f7c8e2932f110a19441f9931b07560fde2268c6722d10fce29d8ae487bf02441ef80b682ff115c1e5409187e602dc1c1817f07f21804044810701222b8c11c851687e702dc20f83ed015617fc2a9809d03c62ae41f2c0ab12fa17fc4c182c324fa44240ec875d132647142c9893687bf154c1edc46305f202ac0e583db02ba0d3c159808e87b702ac2fb81cb14f6129426d43cb887a221498a888e877728dc0348b16873f02ec30e832084af231c4688f9d1f1e095c36587f087232df40348bb0871b10dc22d86371dca04543f292c326f90e2e487864e85f72b6417d863300050bee5718ad908560bea083c0b7020e20e40778988870f10cc1af926e820f02dc0558983035a154c4be84910212058c06180f3095a2a7c083853486f71c145eb830b01e6460a1baca7307a20964546434b8c521e6219dc6290f590ce6231929e864b11642354319884a12ca18bd3b312cd0c3e3808872861728dc4b743058cf6157217bc01714f1050646c814085c3112c18242db802e0fda15dc3e716e10a8618380b6852b07ac018405d87060172001c383000502261c1808884e707ac15d42699f9624c2110c4630529087621b8a6c83c70ae449c41d38a824b2c89740b58a72194444287d91f4202d20cdc54710f902d605a855e814b02947d48026832715049654189887a062c05d40b788fa02da064c0ab0bda154c0d68163017203a40e6821d05be12e426c40bb8c6e0b6c32740b7816e066c0c480bb000e03245a88abf168e08ac31b81e3138a15043288883110a3e8421f926d0f0e2d4c39985f92142155c93540c98192064a0d1c0ab1305064e05b819b01762b6c0d186370325068e00380b703362e4c0c48221175a069c0e28baa816f078c0e981a3033609cc4bd80070872074c31b81a303c6066c13982a108b208ac0c48883110a223c7ce8fa1106a) (ReplayFast.packedGroup 6 0xc00c81eb070606d40bc826e8113013c0018019087e008c17382730112065c040854d0416115c1018901105e2aa42f28fa107dd082e13982dd152d065e5db87f91549013e1608023047e000c00c802305ce09cc0f589ed176e115c27e87650b72311c378808108260a9c0278bc683271184316844b1fde436441b820a82f306140c08aa4811326843fc89e68047008c044817913fe065c4c6819314824b3c514419382f2022401189ff032e263400180192636293c319819314524b3434092d0832705e40c9825d8d1229120cbc00300324c6c5278081126629420c9c08902f2000c00c802313fe4c6c52784570796064c528824b115e1a0432841938afe000a0bcc47d0112000c00c802302f2115c0c9843f0d89064e01280b7148218cc1c188fd13420f2c18041798006006401280b71482069c0448023152e279c5db85f90c521c143f488850abe185c50b40898006006421f802300b6000406d810b0c6605e402e86c500060064011805b0002042c31980db02f2017422b89eb011226820bcc0030f1e09a202ec05b00ba279a08cc05b0002042c3198bbf11fa074c55240db80b600044ff8a49131a092c0cb405d80b62a5c9ce8bb103261fc2011c003003210fc02e82970046036c08c8081092e173c52841198d8a263206dca451f2a4a0c7f78a29131a030c1ae87e9258e2f3a011c00300ba0a5c00c805b000229244c6824b0a82008c069c57d14890176001801900ba06bc527926d11a617c441a8a4512f23e54514405d8006006402d8001021618cc0d38a4f177e27b42a0802308f22eda011c457057d000e0118003004a017402d8a0915b218d40698af101b6298c5bf825c81b7008c31a80d315e2000c012805d15b2282402d8275023201a457a40d38046000c012805d15b228245358885111e1f6441a8c2b02f2298c13a8ae28047008c1f3800300b6009451a82e71716034c543831512662e3a069c02307ce000c0128a3505ce2e2c02d8275023201a45c740238006009402e805b0102008c069829101b624cc5d3429181b60baa069c05b004a28ec528931b1266293a011c0030102016c2a6802500ba034c1578023151a2aa4566843f0bc60a42011c081004a017402d82fb004601a45d3402388b618dc21f802285f709d402d806917750abe001802500ba034c04082eb05ce0abc55242eb88b60ed45d142af8006016c31680f104ea0b9c1578bb681a7016c01289ff14763b943f28fa101a6237a157c00300b60abc0cdc75d05d5036e4a48c2a80d303c42a480da80470f4c034400380062b4400180230336017453182f594122b6413982e716fe2bc412ec93315e9066e05b8a410c66008c00189b114c6074c575819b15e209743458ae284bb18cc0e98aeb08560d8c6fd8bd10e6605dc65f419b816e290400193e30baa069c44282fb15b20ff481540238006008c02e8a0903362b620cfcfa104b9066e173823f15e1008e0118003016e29040cd8af105ea26f45758ae30a8210ac1b18794833702dc520802300064f8c4478835194211f457140238006008c02e897f135209cc1738239135d008e0018023052e26ba011c0b7148211449f181a7110a26a47d0819f07f211f493387791355000e001837b0336008c18a810b000224cc543431587ce2a1c5bf8a3480471b1c4ea837b0336000c18a89a100460b2e499810a83370dec0cd82cb016e18dc543835703a61a2c5c242cb8d8e066e4ea837b000626842fc82cb033627aa165c0b708b6268431b86611f3a09540de83ed0d12279c11182cb06be02bc4df43859f2a09ca1bdc00306f602dc11c83148047008c4c6437b80063e54806831486af4fd45be426f8f1e3aa2001c37b06ae23f44f689a1000e1134001826f27c50d5e1ab837b8d8e0f9c5c581a705ce290405b8a3486af0d5c4f681af00ba263417389de86af0004085831513da02dc0d393e308a2277c442819f1f42186c4ae877913cd0c561398a49146a1eac4c642f597da02da175c3d3086618dc22c9321121213f44a88833037a1bc42e988552582224432842af87a610cc31a88470f36097c41685db1f3a2bb47728b86852f403405b428594ce11ca0d7cf95016d036e0d784e301b5000600088e7016d036e90385e3093e121447d84d301b50a0e17c84f084eb4a0c02d426988f602da12bc1012365092e3198a50847f09cc11cc5470612127c2fa848509a201c42418ef111d64b9210ed09d2416092a104c62b26d5020e3ed80830411086e7c587f083c70bd43ef41a980da07a20aec43d070609d48b693df02b905fe21983d106d611aa0bdd09d241609120b3c43b04ee0f541cb415da5024c9a0adc4152791054e258812312e504b62ea8114824706040c28a90822b15642b740d38a9a03c4184849f0bea3bc4157807111d6429a045c11f0f3d020604080d301160a5402d81152506048c5cd41158102034c04585d90c66193c4428fa10fb2220c7ce829500b615342d0812317362a3456c878f0ea211146099127128e30cc3488ba301861ccc3788109169e245c0ae83150229048e2ec86330c9e220c7ce829510f62b62045c05b01a6006404085d90c66193c44287d9023e15342a280d300b60064048808b000e2a3208ac9571cfd034e21f80810ab6176402d854d0c66193c442888f1f4220d408a928301a6046409183b7176d)) (q (ReplayFast.packedGroup 6 0x224520810b1266070a044c11b0a8e19ba02ec023000a00dc01c800111fa26342ec82ca807300dc000939b13fe26842ec843f032e042a002c05d000a00e401180b711ce174c001854722a21fa4389888519aa4cbc64e916c80bb001401c8023033e18cc2e9800111fa18a424f80b510f9001601c819f0c6602dc0008003000a022400f805c8113067c31981d3000614fc32887f306d632745964005833e00e401185d5011202dc15081eb0ba6000c00f8633000610f4000805d115a1944442800507963e84961932f1362101c3c3802d0e660572044c001023100e60118039033e175405b88e70ba600045528069893e0c242a3809922a244f4268403187da00c201cc001033e18cc05b800313420c7421f8651110a223c7d088350f0e1ccc7fa8a97193a049201bc00104e6036a011c023007200dc044805b0c520094040809714a100de01c843d0046016c0128003006e01a40c086e7017614e404580f0811316ac6154069804a293c52881890912282201cc02300b60004063843f01022aa431a81790c9d008e2f88022806307440d28194804700c4011808900d22904085803925ba4fd417a406980062dfc4578a45110a223c961890f106a13bc0348a08811326344f3809116fe0442011c0230062067c457888507da17e49618ef68063000421f89a1152e04b44ff80b314fe02241b492dd0062071a059c001152e26840018a41121a02cc447802d106a0492096c001152e26840018463016e067c319864f111e20d409282a9265222cc07387110f390496000800314e60dd42774091931a1eec4d840238002000c47e80c70122067c092812d115e073c9fa87f315e20dac01680228123031c01b8635012104960638003016e067c22486d7115d031e0008aa505ce069c0cf89fe812329040cf80010c9e22143ec8c2b264e4afc09292d1144502264d08a7f059a298a01bcb7f006d00e60008a9713ce0c7c5ac4037825a293a011c00114e604b45994001800208fc0118001052a00dc2ed8ba2806f00041398039000600dc048803904ea000414a8023213e02240018b4f15b21cbc31b8459080a0c841b2825f021206f411b8b1c807300e4000800300460a544ef80c71736034e3f4888f106a0db420540c78afa00e6000823f0002008c14a8ad9011200e4001800104e62f84011829517462d3c06385db059902260008023052a0b045cd40398002008c14a89de80630f4c001890d111e20d423993b106e60b1a011c031000600041398be1004600e404883d301120b9c0698b66807300e400080f185ce2bc2069c3690509022617389ec807300041398239000209cc01c80f10c6e008c1e98433264220cc42a8a6b0f9a18b40cd8bc68073008c000863707a610cc990883310aa29ac001827317c22d9c28c89ec806f0e140004031847e0002011c003049a0004173823f176d000601b80310046000c51d8039141200040698be114521fa444788350111034e01b803901a62822000c0370072282406980371492008c098800104961504328888f106a00e450480311476000c1458a290113148c034c02d143500e601b80311476008c01c8069148a109c9368239149d01a60118037007218b40188a3b0006117c2258069145241ac3c78a1b043a1d4a034c03917c2000a01cc637006e008c524854100724fd412e4011a6523f6c07c924505660ad4008901703ce197201bc069000602dc01b80891f2a2baa044c069033e18cc00180b7006e0be422880230462150432888851f420224571934520361bc43998fcb01c61ae419781af1f7e2b620d7c003016e00dc228819f0462069c578819303421ac465c4069835e01a4011419385f2118c427815701f101a69fa806881f30be4231884f1fb60ad43a58171065d022600f80b680d308ac0cf853f021a1fa4129888300d2137430d8bb080d3216431988150b5a1542011c023004a00c402d8a3b0112294407c873b00d2293a07cc023004a09d45228003011229442448a0908b2064c514803100b637ec1b280f91435064e0018be100b502260408023931a000c05b8023046206e44ef4023833e000c05b82f908a2069c4f680198c56068410485f901c6118c0e588a322f20752001c5f10112064c0f580230006006418a8b8f150e30ac31a87d9110a0794535864f0eba23545c5408983ae064c1398023000600645be8b8f07a602243c28a4113aa1fa418b93ac83af02040c982730046000c00c8b7d13aa10cc1e9853f10be22144478817106a1e6c2398407062e1ffc9a68d368327008c0c9819f14624b74001419f816e009452041938326067c00180810046006451a8a8713aa02dc3f488850fb21fc45e680c30eaa2e120c9c193033f008c0cf82971469067e01180030032069c5c541938046000c00c8b8b025a2a1a044c023000600641738b8a809f074482a40238006006401182e7087e013c098808903262904085819f0387070c5524193887e0b9c1398b7f121a2a944428fa10a8e0eda044c04f0262000c00c843f004609cc0f58383011211841708193061a356c48688851f421e243788a16833f09cc0cbc7e902f3067c4424089811208fc0114089809e000c00c843f00460b9c3628bb6809f000c00c843f004609cc027808902f2065c040854d03ae30ac3f088d3076d065e13981eb13422dfc499883a82f3) (q (ReplayFast.packedGroup 6 0x48e0a9812315110b7e17783bf05e50b7600f845700f50b6615d8363038d0b3e0ea8363026d07260c181c8854f0d7415342cd9756033c54842a1838e0a840bf42cb827a033c09c41ab8a9206aa163c1cd07a206820fdcec11cba07d47b641f18daa4cac04641ed925e07c40f681fb1d7107c672381f11c7105b61f5816c84f3083c98380268427084c2dd419d84f2190431382df033a144c47640838302020c49142bf8c821aea0c4d097031100763ee87db1002206400e42afa4ca4a82118c1ff04610ab658a8b21263629a2155c1191b620222153c36103290a8698d821c852f02ac167897c809f013c3ab886e852b02b44334291889e1702142c6a90e4909d621c846c84e73b9408d426f8236252449141c18c76070441f40018002357a135c001154509a600087ca84cb000429b425f800209aa12ec0010655095e000937284a7000466e424d8002289a125c001168509060008ace847f00045194237800227a2118c0010bbd08be0008a4c843b00045da420b80022e22104c00116d1080e0008bb883cf00045e541d980022b820ebc001148507560008bae83a700045a641cf80022e720e6c001147107260008ba0838f00045cc41c38002294a0ddc00113f906be0008ac6835b00045af41a780022d5a0d2c00116c906860008a18833f000459a419b80022c6a0cbc001162106560008b028327000455b418f80022c8a0c4c00114f905fe0008a9482fb0004555417980022a720b4c00115150576000899e8287000459c413f80022cc209ec00114e104e60008b2a826f00045c1412d80022a12092c0011719046e0008b7a823300045e2407b80022e42036c07b00da1352089c5d70ce103fe09082d8807b00f4994846311661c443ce80498e064cd201ec963017201241188451020e00f40c9404992c60aa4024832705de02e40a893088093258c05c932905f2118c083832f007a01240ab80ff264a29ea083c6f10e0600540c940fd82ae10b41aa40f18f021e0c04640e788720d7c1eb832481cb3b8409f8e6a81b7104c8b540d38262008a052c001014a48f419540a58bf20fb40e580ab0482154c0d6816301720292006c9410019024603b913c810300044f880798032042c2f7809100f2007a015c019021617bc048800100f2008c5ab8b99175e02045da81a1150602d4059802a81031bdc6d68842806f006408592d7006e4b5203cc019021617bc048801902164b740118019021617bc04081a11b92158480180788103000457b800126e60004069407980021ccc03c91f516ad01e621c8733010201e43c340d980022ea49368bc881a701e47678f9d105a122c5a6926d16c9031e31e86b2818b00048fe8b5681771adc43540b7800234ba05ac00116ae4d6c5cc4097812e000468f40b380022d5c8fc89e4813304e409e81451c61025e00089e513960d6c4e940238032042c01188950bde11443ae81d901fa23bc071824880470064085875d0045024631f849880470064085888d025600640858895022607342f788ef2582114423a88b1033a064409b4019803205a40114019891a0062045c4630566410c8bb40198072008c42680188057326c401831a8033000401181c9003e4dcc00c8be1005600940458ab1156e0f442db823915dd022e5f0802b0c7614340008be116060dac1e883a08033008c0e4801f004a0064040850d011300045b64019800207249b98463087e08c422882f9109e013c00c8089156e2bbc1e8873b165d006617c8451003102260008bf702fe2ce2040c001158e36c4574407997ea231a015c62d07da0aac6e982a925ea120c176802b0af2255c90880bf0a3d013e99482a901ce055a011c04f2536008c5b9847d009e189c94d8023173608bc02780232536277c0a18ad8809f0004011804f0576274c02dc0010559013e1608023009e3ebc3028fb70071013e0008023009e0ab4012404f8002277456b8b9906c61bac7ce882d0fa900e60008ba8806f104c689402380461a64011846503a24b647d783ed18521814308804f006e1d6c01c907904ad00e61f692d903a200e201bcfaf0c0a0fb496c81d108ca00da027c023009e3ebc30283ed25b207442328d13037610549548079109605dc02d805d80022f2202dc55924f2174c440404f9f5e181496c933107da074414e847f007301ac2ff8222806f013c1e38075082a41e41244023a12e008c019c00115ed008e84b80011722008c0a18031a12e009600089f08047425c23e801f80022ef2003c75d1e7500162fc80308007104c11e40018002000c12c8006800317c400f80030002020400282648003007c0008025000a2e6c51d87bb15b1007e2f8801f000a000c4ef8b9b14764fd40698ad8803f000c05b801f0002000c05b800513be2e6c9fa8ad908ce1fa444188850fb22c247c28fb5018600cc0628b9f0e0a3f2c20a80231ad62e8a011cfa1128e449c34e8869000a253c114819f0c6605f42ba873501b2165c37284110b6a16cc0de80e4800300140008a8c800b008c2e9800500b600dc1ca803700ba30ac3f088d3128e1bc401180052636000c01c88c90f1e2edc601848901e101760028025006e4c6c5274039804a063a01bc023000a031c02d854d000603842e9849f020e159480193db02de1d1439f8157090e1dbc39086fb02d900160028023000200dc01c931b00ba) (ReplayFast.packedGroup 6 0xd5c13982d90002081c2ff809704a609bc0bb807902fe062c10e811b02620d5c03c817f03b23eac1f481cb101e089408580a30dd61f943ec81cd0f920752000c26f02ee081c098835700f209cc12982d9012e17fc1b18001025a09040c5820b1f560fa40e5880f043e089408581bd014632943f287d91f6a1f24167426f840e09cc137827986c601ea137c13106ae01e40ec826f02fd09ce00f836906d6013e044804f0285006600c810a84d3012c2859068849b016c03c422d94d20d8454041f3826207cc1b1836b1619081e916847d040e0d8c00f420780f648b41034229803e0dac0a1420788fa04c41ab8079000a0972102cb9506d62c620c2c44304ee0f540c2873b10360eb2094c35d025107fe13981d883f71114221818883f302241c7811883df05f416e843908e220bc3ec874907c2248c0bb840d07650436067810d0a7a05243de87bf1f3a1f640f78cca83e72ddc4f1836116410566808815883bb119417741cd9f6a0baa0d5c46504f1001e2318006833b0be42954123824612c2059c1310165035622780d4832306440ce402b826200aa07fc0ff1295068620a831882df4b644524079826201e20b0c6870609057e2328a02828b0ae44ac40e184ca06d40918ea8817f0734126861f0341026653d90ec80fb09a4125835f032901562ac82ae8077076460990d304e5002e005803b097a130403e81610049002e25e8055069a002c390407d8d62014403e84bd0da6400433692b280171b4c87d8099238a143c02a8345069200ec0058051132e1ac4369816f01c2183c05f814505360ca40ee414586f20e7494840e18016038202ac099238a00ec02a82e3001601444cb86d30d62057c0a281f30a0643fc2de81ab0c8631e431088f9053506ae04c81f30256338402a81ab238907ce3588055007602648e2815f028a12f425f86d321f61b4c0f9851b1c0214742e584e10b0907ce03e80b90c2a04ba0a2c6250a2205120afc6d302be077c87d415f80a2265c04c91c50076002c25e80550da601f401380b902be445c87d816f8b7e170c342415f8c4a05160d580248133057c2c38099001601444cb803b097a1ac40f9834d06920d141ce829b02de02fe4cb807d004e29ec05f8025028a18820b7c16f11ea1c820f9c6d300fa002c02889970132057c2c39001007612f402a82e3098207cc013812f06fa413a0f9c0b9017e18840a281630049057e02a82e3098212fc0f94099897e015417184c10b2207ca01dc4bd098233f401d813100a2265c369807d0d62002c04c80b9004e057c0fc8d1b03f6141425d900083f715a42b580910fd907e6028803b0132057c288807d017203ec116895682bf04c4132907501a641a20a2c6d300fa18fc8004099898212f4377403b897a12fc02a82e30982081401d814502be02647704145807612f425f805505c613040fd8207028a3d340fa8ebc82bf09ec455403b840a12f425f84c10452057c377803b04f607fc0fc8eb2845312f426086ef097e00ec0a281ff1dd100ee01d8205897a130467e403b897e015417184c1115600ec102420780aa0b8c2608e42840b09ec71c41f783ee2bfc1b48b1e83ef0d9c1b58b5083e70894455826482bf057c0ff81f282bf397c0fb8e3a82b3442487d834e820f0be4381810702422182091c1eb0245047e89e84d8820b44f439040e18ace0402023c1c9058e075a00bc5f1023e4b6490f801709ee041408f84671f4a18c4302860f0912251417b81590fea09940af8985040a080c0bf81d5034e097c023822909ba1bdc0708539242646a439985590b3a08720afd21f023e1fd4132815905ee005c27b810502be08160ae83d71dc206fe1b2808882bf005c082815f008f487c08f87f503aa005c27b81a705ee05fc2338945020a3e943098177008e3f9c3a181bf0e66105c17084c882bf1b641d987610e22081200bd21f02b2005c08f82650392251417b8571020a00e474e817c820b119c08f894505ee1fd41de8a1505f20bfc2a9810481c3119c08f84f702be105c2278761069e1c441f0820507660fd44c29109078206f400b820f01c21dec26a82650ba601fc264831b02ba0f5c10387d30fb205f48c5805c82bf047c2338fa502c2057c309803f037d0d761198621017e098a1abc05b00490d5647492d282cf23340c2881902cd0cde0678c9486574c8c996406180c2042a135c3dd0d3508be2eb8183233245f20e4c1c907ae0f540e341c9831e0f4c0cd41bb839206ec0e6818b045d072613581c902d10c9e48c8cd4864b0c8422c8bf517c50c8602d8038863f493c01140b18c72180a038c0b100e21342157c4dd10262faa152c181055d088e2ff82a5278e088a18ed2bf1fb2210a151c33705720aa47388e670d7a0a8c7d6889922ae40bc73289571cd9097e12f81d4863705fc0ea838f034d0c5e21c8443034d0c5609e836102590c3618681c7086e05a2186c433087a05fa180c1cf1b62074a17dcecf03250bd6086810f0481034609880d085e704c408180d11cd502de087811a816702dc05940d192d603440d642ef841e0f0c01342af9c820abc74d42eb80b62f340e342e789ba14c2170c94507822852149c293213a010c0b14237918a0e040f4415d832a04f41c7813882a717e4034401d8876007411d40d7832e0aec1e8811a81a3034411b80d702b9034606880cd02f1)))) (q (q (ReplayFast.packedGroup 6 0x133c26290cf00c2020e087807a80c300940a68c6d1d1e3a343e29303021618e42d18602805f00bc1f685530a9e00942a3806101060754067817e8107153c2a38553004a002403082cb06ae0044041865f039d020e2a78553004a0184067817c80c3153c2a98009004a151c03080c50106153c2a983570a8e0094030830107a20bca030c54f0aa60d5c0048011004a151c29c814300c2026c0bf817902d204b48ca8793070d026e1ab80250136071c05b821a81370d5c186802501361f040a582dd014620bc3ec81cd021e04da051c07f08d6465406b409b8fba20c40e6807f839e0e1c09b40618aa6153c00880250a72018441e817c80c3153c2a3817d023214e42a9854f004a00441ab830d0e561f743e0814f00fe214c17c8109005e118c802871b08c60b9c2ff88930922056426b402f8012153c2a98547002200bc0be8265004a0b2c0428357054a0c82017c265004a39a478f8fd502850026004802b8aa6153c0128547055500a602d802a80130fec2a9854f06ae00a4051828b005201840578265014600442a9854f1dea1c6c38e800900721a7c00f40099dd63bb434a8eef060e0ae435b86dd1136227c7f888991f5a404c07a845104ca1194673860508ea026c1918ec701660024265802f1c81026e67d8235065e0adc0db809b0bea3904774823103ea3b8475a82e304f63b541a08520805301842a380af04ca028c15c80110aa6153c012832b1dea3bac74d871b0e3a06ec7778eed0ada1adc34a86dd11363fdc01480b9064100a62a385532646004417c84670f6a1fac134802909363b8a030c547015e028c0088553014e02ec77a871d007a018205dc0af014e028c0088ef5053a1c74302862b01b62304840823c814f02bc13280a30022034426584cf098a029c04d80bb0e36034c75881fd1ebd02ee02482b908ca02ec38e833105ca0ba40ee830302aa07c205dcf651d623d7c7b380bb1ea5034e38c871b06620ba47a840d1815e0994051854f002200b41f582dd114217d400f843908e220bc7d080d8815f03442a78553004a02bc06980a3193a0fa40e89331238e4d5a068c0af0146151c96b83ff25e6442411140a38aa6153c00880a31dea1c6c99440b39dd63b8c33286de8147009403bc12b05ea3a0a008c0770a8e154c2a780250002099400880a306ae03e423180d10166015c0e482f91fb64014922935f20820e9c0d880e5077a050c0f6836b0bea1dcc07040d18aa6153c2a380770022028c07c802506ae4ca408180d1054503e6012800106ae099416c80b985ba05f4480801e814714e41fd845d004a0d5c05c80f901460a0c18a40f980020994344815d06ce02140d7810d035902e6012800104ca09f419080b90d12060421e80d1027a08ec3ee87c1245e105c91180830212211205cc0a3062a1124838812101f100461608010810706546d8813880370ccc17e83eb02aa057a008c5530a9e151c1ab8077004a09f400080b90106004405986e32572105c17f819d26be049c46e862b0036090a008c46308a20be400840838106009205cc5530a9e0d5c012800104ca015c96e810b005a0b6404b801f06c611442ad820b0c5641bc1f5824906aa11fa03bc0770e36483203bc5470aa6153c0128077010709e400f4077804a08a401e801f06d20222030c33101b60a040d890992662096a02bc083045202e4030836b06ce015c2c1813100ee2d1c35a818903f624943f083e111a60e943c54077980e044202bc06106d608a402b8165152e015c11981b90172020c49287e111a61f74429806106d601dc378870510860cdc5c94077826a08a2030c0b90452020c2b68057022601840b28a69030624943ed881901fe01dc22682ac80ef0be4232823300ee10c207fc44505f211941b8841506ee0dfc58a873b020e4c62030c08302262bf407f8a69257a1f6c43280b9045204c40308b15048e0f8408583a522e1018604192bd0fb6219405c8229026248841d6806103ed03fe0898afd017208a4041805702621ad43138b1525ba098407f817b0216004c60386f70622120c0fb411386d22c1402b8233037208a402b81650172020c2b68207036a05942b6826713a102e61038264810708a405c836b00ae119410382330c82044c0b282bf147e2a4403b80851f7e081409183d5010608042e981bd04c604243318bab0a7a062a03bc46508361e0403b41138c8202e41b3836b0d762d4a05cc1430c821aec5994077820e1ae202bc2530c8208940988057021602e41b58253136a0d8c35f8a65040e072c49285d7022a1f6c5838865062645c202bc0b906d6094c09889b506c61afc53282070396015c0f989250fc2234c123832c80af0794981864108ca188c2f0924300ae158403b86cf0ebe05c435c812881732c941298131136a1afc1168207039619041b0808501722dd4067912f0fba1f040a4810b0226089635d81f282271114232822f037a044c1314149a606042429e81488173094c0988061026226d412986bf045a0d8422282070396021432084650172098c089822503e5044e22285d7022604541e790df16dd08962618252817304c44da870504a6152c10381cb037a07840ed822f03e624741a5820f0172235a10fc7af21f613620e5c9c114220d84515418b95220b3422288410e5504f6153819706ce092a051c18906ce04f2000c47d0262) (ReplayFast.packedGroup 6 0x71c0c083c4802305f416e89010071003e0048013000a00942bf8011001e03ac19880510086041426a4011800a009400b801302d6119400881e103b6083c415808f0a260304198833309ca105439087150cee1d6c366930505310046002802508ca004408b80df04c618444944011800a009423280130366005c0b580010afe004400c801b126a0f241e6842503420e6c197872522da1dcc2cd401ba2121c8445f806f17f500660088005004a005c065801909f63cca00cc4fb03b900460028025002615fc1f5872500221d9c00c82f10126077200cd10900b1004695b81aa800b0004002800902620044382801302d615fc232891d0bea0c2424f80871ae601c43dc90990d26356a008c7050006114407d80490035001600f801302d60004004800500060a2c1f58279005e00fc7a54005826200440be4001802615fc23281d10bf20274012810b0002001400c82f902b200ac034802500c2002413f402b804a0c1c1ab8039009e0f440a98009005e00aa00cc005002617e404e857f003205f401280410186033c3aa811880830b7400985f9013a0d5c2bf8019061a05f4012800118261f743e08041023602dc8ca81470f4a0752020c0130afe17e404e801902fa304c3ec882f002617e404e8025000211c2002c005002617e404e83570afe0064186817d004a010406680888083000460987d9105e1f7440082dd0072007c03d808908d6100c0f14005800a004a01fc26507a600e2009c01304ba004c0be80551f3200fc026801705ba007c13280b30081013696e83dd08ca013489182b1233e00fc00b910900ae002402cc0ad09b1015e3b3807e809b00fc0268117052901361ee809f041d004e23280030afa00fc0b784fb022e004c280833d03b6019a009c00307d615f401f84fb0006004c0ed824f0831004e2be803f09f6119411e860f0c0a004c1228f21049d004e2be803f000602b400180550afa00fc4d692dd08ca0134178801322120cd416f895700121352026c57d007e119411e860509f605bc001824f0a26092402682df02b5015623281d125aa015c02a8003003202a41f4867880af0b6c1f8803e80ab17c4052803e8083017458581c2807f0d5c01c801f00ba00fc34f81c2807f0d5c02e803906ae009403c931b02f900de3ae82508063087410181c7034e06140c74029832608ac02040238236049410582410b9204da001c003004600a403183568053008c00180291f2a035a014c0090052008c05d40298006008c014803108ca00dc3168227188e00fc864847501ee105410782d303da183c3b58175079a01d4241403f8006008c014803108ca00dc1138025007e096c9c180f7210100fe0018023005200c42328037044e311c96e803f0946407c107837d2662015426c821f0c2a0f3202ac7730ed61dc4138403f8006008c014803108ca00dc96e84db0ee602ba01bc023004a000c01f90c901b601ac2cf4031800618b47ca817b0afa008c012805700523b8476381c9017e02d2014c57d099a0202011c059000700c4011831f0c82189c01b8191118611d407480dd041a000a011c0310afa008c014805501ca009202ac0310afa00a40128017017214b410b836f19ee010402a8eed00ee06b40d281d3049608242ac8387106a02c203bc6f7039e04dc1e883ed00ed015694480e08083066c09c813f032a067c31c873b00a900c6132803100820d5c4d680b901ca021477080b387ae050a042c03100820d5c27d85010c0a0f3c04280b3058a05bc08b828f01a902ce1de85d0810b01040188357135a02e400b80d080831ad4018d09704ca15f40e4803100ae3b8402080310262119401f857d00ae09940598e41010a063a01fc28f007e459412d40b38afa119413281c90062015c0988041018603e422880f501c6083c12d80b30212390404281390a7a1ea207cc57d0062015c020909d01c303147634031808200c407780e101ad039600b807d0171038607486ae8083425c02040db9f4a096c302824509264e0a020c57d0082009402b8009005e3b9a020c041135a035e06b80b8808319043139203118623b4209811704da01042aa40d7802e01f4069c0c51d8e002414940d1827206542bb8196818b02240a18277007102ee2be8025049a099205cc57d002e02e427d816f0a02045c30280d501d20b4a05cc18f034e046c1ac81c7016a3b1c0bd921522c64814315813b0e760872059d111051e4b4a011c9ad0045026e04d817c815f1c8c04884d4814f01f408d81a706b2063a051c03904d6050a04dc1810641002e26c800b09b5020e9a78ec680ff002425a407784ee0d640a240618a7a0752017c53d023100460048119005e0044012402f86ae0094067800104ca0c840c0853d1d420cac737402b804a00041f68f4a802314f477340098be2154c2a78011001200bc00f802506ae01e413281c900c200ac2288ef50a721c6c38e84731f9620b441880c31f3a1f043d4814f021202143da82fa80c3153c2a98025002201dc2a3802f0aa6153c012835700f209940088009003e14e40308139026e01fc042810f1bbd0186004854f0aa60d5c017802500f20994030808502850186004854f0aa60d5c017802500f209940e48011003e14e403082dd010604240a687c1106210e42354083804a020c71740618012153c2a98357005e009403c80110a72)) (q (ReplayFast.packedGroup 6 0x5600585f105ba001c0be801f02860f5c10c40119a7e1d7400783e106ee0a3422685eb006e085400785f1002e009400480110cae00ba008c017004a02542f5800f001600040978151017a0ccc918916910e1003e006800f00160f8400380090022005402182c8802b261448984d5101a47fa008c00d001e17c400583e1000e029c0048ec700220b5c16a80151226395c0328f5727b21b342938f60802b003400783e10579004600785f100160f8400380a71dc1003e00385f10016029c00b80d30049003600381428017003c0058017004a0024006826507da17fc055849d023e0244045400b8012002c3908017004a003400382650e261d74231897507da17bc67591450ef60dfc0d186ad01f9003e004800b0e4100362f881eb0065002e00b802500160ad40088005001a005443681c502e2003a006c463001206340064015800a005c0128015008a003c00ac017004a00440028007001200040a08041005a0a5c0144005800a004e2f8801e80230f841f683cf002e00942f886f10022004c1a1817d03760f12009c007062e005400992ea802b063c0eb81a7038e0874421873b02cd004600b802508c6004438b88490ede1dcc00583bd07720acc37880150b3649542528026802b005c012817703320f140be401187c20fb400582b50be2001c0048723006a451400a9109002221b40b8808d0d060a1426a8e7f000a02d2008c00b002e00940048723002a001c8a283e107da17c43788011068609940028030802b002c00b802500121c8c1a38007228a00d41de83e1077e0ad42f886f1002a17ac3ba90e70d4e084442d82210022114451087088023011c00d400b8072005c012800b00321c5c374802b0e260f8423180090bd610043ba801d06fe0f340ef801109b6028404c88fa80230f841f68017004a001c004901f19c245b40298011277d00e600580190e2e1ba4015871307c20fb423186f1002a00240008645080200e404680f106fe0f3401d872d0ee20c9c3428cd48077000400b8025070208dc0d48073100a01b201cc007001200042c0830f0d5626e4014402b80121d743b58155050a1ee200cc00b001200643b487228033006400b802508c60d44212884900160fb400483cd00560e6439187730ede246c21686a90142136a015c017004a0d4c08e8351000207a40b9842500121c8c3b9876f0e6233642164019802e00941a9811d08c60d4420b84251fb6002c1f083ed079e17c4378800900021d6c3d981330e461dbc3ac908712ee1704150817d00260862005c00b0eb61c4c19c400b88c60064005802b0eba0ce2015c46300320024005872306a20ce4216876719b100663ab932a8017001c0ab86ab057a050a003c007002e00ec012400780721bc400b8025001600f40be800707f600640eb401b82fa087418e81c6800f00f40be8017004a002c000800702c221b40158d3f0f1e080c0ec81d705ba070410e400786ee0fac01f80071bd6006a003c3eb007200fc17682b1020205c4154803d02fa00042238006807f0a1c00d8447003d006e1bb803d02fa005c01280390de200540058001245e075c01f801b12461f5c7ce81fe803705dc0c1801b053d00fe23190d102d900f61f1801e8077002c0024039802e009400580090e4a1e3c019c005003d00be023801e800f097c01d40058386001403d8001006610e40098017004a001c0a183d708de20b47ce80c7021200bc5068038805f004c0e18001006610e4003814307ae11bc4178fa10d42079c002807b011200bc1b2803d030e031404180d8807b000401981c3002610e4003814307ae11bc4168f9d018e042401cc009008d001e0e1800500f6118c00080330c7a10e40098017004a0aa401c8089007a0ddc1ee9123037a09543f28f9d000e3e841c982f1005e05f45f78290807b10e400080330386004c01f846f0d4220b40f38f9d018e04244b24039800200cc0098017004a00f417c896301e604247e380c7007e247a002c001006610e400b80251dca3e7441680e7028613cc04480050072028c387817c808f0004019817d002e00942a2863d0872004c3eb87d91f3a20bc12a81bd008e0124009846f079e4bfc05981c280931f5c7ce8ee500f5011e3eb8f9d1dca01ec31e80130fae3e7412a81bd0c16011c0a184390fb220bc00981bf08e1011e00b8025008b09640524043a3fe4e2c83d404181de20e40b1400b801202a4161800b24f900be04487970231002e2ff800a805b005c064802480570f843ab87410eed007638b93590ee9006e3a4821c8023011400840178be2007c02d8039000200cc02d801700f205f43e88ece802f000413283250065004e00082568023012c0b1400588ae0f4c493400385fa055489240018be200040028013000600940d9800f83f205f2001c01f00020014044887f023100060028001001e005c016802506ae000c114804702fa022406681c302860c8404d82770039003e0098005003e003c012809708720b74238882f00221f6495e8088802308e40be400f801e004c2a6886d02860fac0088377067e027c844851301da0cec0139049031a22dc0804011802606cc0be82dd003e0014000808900220d6c13284950071004615d8901047d003e00f80130366001415c807d03de0c2c07040058002004c0b58005004a005c0d9817d04ca003c37880110033) (q (ReplayFast.packedGroup 3 0x17ec00040038f1a00060068001058a005c01280090002058c001800b000e244c8a284d509b20b4439040038002005c43380248003003c00b802500120004002804101490006007844d0016005c012800906ee0f8414680110156025400980030002005485c874110da1d5c390803b079100060008645002e0094007844d07c20ddc146800324620a2433f875b0792209484381e902e6108c1d880210e92084c02f4015801e17c400b8025001205c419980ef02a200ba009c017004a025405580110016003c0038009117e361c39086f104ca002c2f882dd002e003c0038001004a005452580230026050c1af83d704e9) (ReplayFast.packedGroup 0 0x3001200143358000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35654 : (runProg 6 (evenMask 217) (s35654,get4 s35654 0) p35654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h39 h46 h62 h63 h64 h80 h88 h91 h100 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s35654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z586 u16 16),Z4922,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1468 29),Z6004,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z6638,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z146,Z3756,Z146,Z146⟩,⟨Z921,Z5104,Z921,Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6142,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z296,Z4130,Z296,Z296⟩,⟨(R u93 Z1083 93),Z5320,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1949 u46 46),(R (R Z6309 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2772 120),(R (R Z7445 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z471,Z4735,Z471,Z471⟩,⟨(R u93 Z1299 93),Z5553,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2159 u46 46),(R Z6468 u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z615,Z4957,Z615,Z615⟩,⟨(R u93 Z1491 93),Z6038,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z6688 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u100 Z180 100),Z3799,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z957 u27 27),Z5172,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u100 Z1750 100),(R Z6186 u88 88),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2529 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,Z4256,Z340,Z340⟩,⟨Z1121,Z5366,Z1121,Z1121⟩,⟨Z1976,(R (R Z6340 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z7490,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z498,(R (R Z4767 u63 63) u127 127),Z498,Z498⟩,⟨Z1344,Z5633,Z1344,Z1344⟩,⟨Z2189,Z6516,Z2189,Z2189⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z714,Z5006,Z714,Z714⟩,⟨(R u29 Z1508 29),Z6072,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z993,Z5213,Z993,Z993⟩,⟨(R u100 Z1848 100),Z6220,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2588 49),Z7345,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,(R (R Z4365 u63 63) u127 127),Z366,Z366⟩,⟨Z1158,Z5425,Z1158,Z1158⟩,⟨Z2045,Z6384,Z2045,Z2045⟩,⟨(R u124 Z2976 124),(R (R Z7572 u88 88) u116 116),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z519,Z4799,Z519,Z519⟩,⟨(R u91 Z1406 91),Z5802,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2232,Z6554,Z2232,Z2232⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z774 u80 80),Z5067,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z6108,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2478,(R Z6862 u64 64),Z2478,Z2478⟩⟩,⟨⟨Z277,Z3991,Z277,Z277⟩,⟨Z1009,Z5263,Z1009,Z1009⟩,⟨(R u109 Z1905 109),(R Z6270 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4597,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1207,(R (R Z5480 u63 63) u127 127),Z1207,Z1207⟩,⟨(R u109 Z2110 109),(R Z6428 u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3079 124),(R (R Z7674 u88 88) u116 116),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u91 Z555 91),Z4850,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5964,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2269,Z6588,Z2269,Z2269⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z591 u16 16),(R (R Z4936 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1474 29),Z6012,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z6652 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z164 u36 36),Z3761,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z925,Z5116,Z925,Z925⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6150,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z4164,Z300,Z300⟩,⟨Z1096,Z5329,Z1096,Z1096⟩,⟨Z1962,(R (R Z6314 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2785 u126 126),(R (R Z7459 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z477,Z4742,Z477,Z477⟩,⟨Z1321,Z5567,Z1321,Z1321⟩,⟨Z2176,(R Z6476 u88 88),Z2176,Z2176⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4965 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z6048,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),(R Z6708 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z184,Z3811,Z184,Z184⟩,⟨(R u91 Z967 91),(R (R Z5182 u63 63) u127 127),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1756,Z6194,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4280,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1139,Z5384,Z1139,Z1139⟩,⟨(R u39 Z1984 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2902 49),(R Z7501 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z502,Z4771,Z502,Z502⟩,⟨Z1350,(R (R Z5646 u63 63) u127 127),Z1350,Z1350⟩,⟨Z2199,Z6528,Z2199,Z2199⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z721 u80 80),(R (R Z5028 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),(R Z6080 u116 116),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2440,(R (R (R Z6787 u16 16) u80 80) u116 116),Z2440,Z2440⟩⟩,⟨⟨Z256,Z3874,Z256,Z256⟩,⟨Z997,(R (R Z5221 u63 63) u127 127),Z997,Z997⟩,⟨(R u100 Z1855 100),Z6238,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2612 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4420 u63 63) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1191,Z5434,Z1191,Z1191⟩,⟨(R u100 Z2069 100),(R Z6402 u88 88),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u124 Z2988 124),(R (R Z7622 u64 64) u116 116),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z539,Z4806,Z539,Z539⟩,⟨(R u91 Z1410 91),(R (R Z5846 u63 63) u127 127),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2237,Z6562,Z2237,Z2237⟩,Z3413⟩⟩,⟨⟨⟨Z113,Z3716,Z113,Z113⟩,⟨(R u49 (R u1 Z849 1) 49),Z5077,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨(R Z2485 u80 80),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z284,Z4016,Z284,Z284⟩,⟨Z1029,Z5280,Z1029,Z1029⟩,⟨Z1924,Z6280,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4620 u63 63) u127 127),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1215,Z5494,Z1215,Z1215⟩,⟨(R u109 Z2122 109),Z6436,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3085 124),Z7689,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z560,Z4871,Z560,Z560⟩,⟨(R u91 Z1447 91),Z5974,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u124 Z2274 124),Z6604,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z599,Z4941,Z599,Z599⟩,⟨(R (R u29 Z1483 29) u61 61),Z6020,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2319 109),(R Z6660 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z172,Z3765,Z172,Z172⟩,⟨Z929,Z5141,Z929,Z929⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z314,(R (R Z4188 u63 63) u127 127),Z314,Z314⟩,⟨Z1108,Z5335,Z1108,Z1108⟩,⟨Z1968,(R (R Z6321 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u120 Z2817 120),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z486,Z4752,Z486,Z486⟩,⟨Z1328,(R (R Z5580 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2180,(R Z6488 u88 88),Z2180,Z2180⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4973,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),(R Z6056 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z6737,Z2382,Z2382⟩⟩,⟨⟨Z188,Z3818,Z188,Z188⟩,⟨(R u91 Z971 91),Z5197,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u39 Z1783 39),Z6202,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2558 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z353,(R (R Z4310 u63 63) u127 127),Z353,Z353⟩,⟨(R Z1144 u88 88),Z5398,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1996 39),(R Z6356 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2942,(R (R Z7506 u88 88) u116 116),Z2942,Z2942⟩⟩,⟨⟨Z506,(R (R Z4783 u63 63) u127 127),Z506,Z506⟩,⟨Z1356,(R (R Z5724 u63 63) u127 127),Z1356,Z1356⟩,⟨Z2209,Z6538,Z2209,Z2209⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z742,(R (R Z5046 u63 63) u127 127),Z742,Z742⟩,⟨(R u93 Z1534 93),Z6088,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6806 u88 88),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1001,(R (R Z5234 u63 63) u127 127),Z1001,Z1001⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6248 u88 88),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u113 Z2616 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,(R (R Z4467 u63 63) u127 127),Z380,Z380⟩,⟨(R Z1196 u88 88),Z5455,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u100 Z2074 100),Z6412,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R (R Z3021 u27 27) u60 60) u63 63),(R (R Z7642 u64 64) u88 88),(R (R (R Z3021 u27 27) u60 60) u63 63),(R (R (R Z3021 u27 27) u60 60) u63 63)⟩⟩,⟨⟨(R u91 Z544 91),Z4817,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1424,Z5890,Z1424,Z1424⟩,⟨Z2241,Z6572,Z2241,Z2241⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3727,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5083,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6124 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z288,(R (R Z4048 u63 63) u127 127),Z288,Z288⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z5297 u63 63) u127 127),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1934,(R (R Z6294 u16 16) u80 80),Z1934,Z1934⟩,⟨Z2734,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z4676,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z5516,Z1254,Z1254⟩,⟨Z2144,(R Z6452 u88 88),Z2144,Z2144⟩,⟨(R u124 Z3094 124),(R Z7711 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z569,(R (R Z4897 u63 63) u127 127),Z569,Z569⟩,⟨Z1451,(R Z5984 u88 88),Z1451,Z1451⟩,⟨(R u100 Z2279 100),Z6616,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z611,Z4947,Z611,Z611⟩,⟨(R u93 Z1487 93),Z6030,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R (R Z6672 u64 64) u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3793,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z933,Z5158,Z933,Z933⟩,⟨(R Z1735 u36 36),(R (R Z6174 u16 16) u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2525 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z329,Z4203,Z329,Z329⟩,⟨Z1117,Z5345,Z1117,Z1117⟩,⟨Z1972,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1972,Z1972⟩,⟨(R u120 Z2869 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z492,Z4757,Z492,Z492⟩,⟨Z1335,Z5603,Z1335,Z1335⟩,⟨Z2185,Z6500,Z2185,Z2185⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z671,Z4986,Z671,Z671⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6064,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6764 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z989,(R (R Z5207 u63 63) u127 127),Z989,Z989⟩,⟨(R u100 Z1800 100),(R Z6210 u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2577 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z359,Z4316,Z359,Z359⟩,⟨Z1149,(R (R Z5411 u63 63) u127 127),Z1149,Z1149⟩,⟨Z2030,Z6368,Z2030,Z2030⟩,⟨(R u62 Z2964 62),(R Z7516 u116 116),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z510,Z4790,Z510,Z510⟩,⟨(R u91 Z1388 91),Z5738,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2223,(R Z6546 u116 116),Z2223,Z2223⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z767,Z5060,Z767,Z767⟩,⟨(R u29 Z1556 29),Z6096,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,(R Z6826 u88 88),Z2469,Z2469⟩⟩,⟨⟨Z268,Z3980,Z268,Z268⟩,⟨Z1005,(R (R Z5246 u63 63) u127 127),Z1005,Z1005⟩,⟨(R (R u100 Z1869 100) u116 116),Z6258,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z7417 u16 16) u80 80) u116 116),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4549 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1202,(R (R Z5463 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u45 Z2084 45),Z6420,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3033 124),(R Z7660 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u91 Z548 91),Z4829,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5946,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z2249,(R Z6580 u116 116),Z2249,Z2249⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z906,Z5093,Z906,Z906⟩,⟨(R Z1655 u80 80),Z6134,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,(R (R Z4119 u63 63) u127 127),Z292,Z292⟩,⟨(R u93 Z1070 93),Z5313,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1943,Z1943⟩,⟨(R Z2757 u56 56),(R (R (R Z7438 u16 16) u80 80) u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z460,(R (R Z4707 u63 63) u127 127),Z460,Z460⟩,⟨(R u93 Z1286 93),Z5536,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,(R Z6460 u88 88),Z2151,Z2151⟩,⟨(R u124 Z3101 124),(R Z7753 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z579,Z4912,Z579,Z579⟩,⟨(R u124 Z1455 124),Z5992,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2284 124),(R Z6628 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z587 u16 16),Z4928,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1469 29),(R Z6006 u116 116),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6640,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨Z147,Z3758,Z147,Z147⟩,⟨Z922,Z5109,Z922,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6144,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z297,Z4132,Z297,Z297⟩,⟨(R u93 Z1088 93),Z5322,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,(R (R Z6310 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u120 Z2773 120),(R (R Z7450 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z472,Z4736,Z472,Z472⟩,⟨Z1307,Z5554,Z1307,Z1307⟩,⟨(R Z2161 u46 46),(R (R Z6470 u88 88) u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z616 u80 80),Z4959,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1492 93),Z6040,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z6692,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z181,Z3800,Z181,Z181⟩,⟨(R Z958 u27 27),Z5173,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u100 Z1751 100),(R Z6188 u88 88),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2530 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z4258,Z343,Z343⟩,⟨Z1127,Z5368,Z1127,Z1127⟩,⟨(R u39 Z1978 39),(R (R Z6341 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),Z7492,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z499,Z4768,Z499,Z499⟩,⟨Z1347,(R (R Z5637 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2191,Z6518,Z2191,Z2191⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z718 u80 80),Z5007,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6074,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2421 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z994,Z5215,Z994,Z994⟩,⟨(R u100 Z1849 100),Z6224,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2589 49),Z7370,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z369,(R (R Z4367 u63 63) u127 127),Z369,Z369⟩,⟨Z1167,Z5426,Z1167,Z1167⟩,⟨(R (R Z2056 u36 36) u56 56),Z6386,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z2982,(R Z7575 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z525,Z4800,Z525,Z525⟩,⟨(R u91 Z1407 91),(R (R Z5806 u63 63) u127 127),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2233,Z6556,Z2233,Z2233⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z776,(R (R Z5072 u63 63) u127 127),Z776,Z776⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z6110 u16 16) u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2482,(R (R Z6886 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z281,Z3992,Z281,Z281⟩,⟨Z1017,(R (R Z5267 u63 63) u127 127),Z1017,Z1017⟩,⟨(R u109 Z1906 109),(R Z6272 u116 116),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4602,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1209,Z5488,Z1209,Z1209⟩,⟨(R u109 Z2115 109),Z6430,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3081 124),(R (R Z7675 u88 88) u116 116),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z556,Z4852,Z556,Z556⟩,⟨(R u91 Z1444 91),Z5968,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u100 Z2270 100),Z6590,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z593,Z4937,Z593,Z593⟩,⟨(R u29 Z1475 29),Z6014,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),(R Z6654 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z165 u36 36),Z3762,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z926,Z5122,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6152,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z308,Z4168,Z308,Z308⟩,⟨Z1099,Z5331,Z1099,Z1099⟩,⟨Z1963,(R (R Z6316 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2787,(R (R Z7461 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z478,Z4744,Z478,Z478⟩,⟨Z1322,(R (R Z5571 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2177,(R Z6478 u88 88),Z2177,Z2177⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4968,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z6050,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u100 Z185 100),Z3813,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z968,(R (R Z5186 u63 63) u127 127),Z968,Z968⟩,⟨Z1763,Z6196,Z1763,Z1763⟩,⟨(R u113 Z2555 113),(R Z7209 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4288,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1140,Z5385,Z1140,Z1140⟩,⟨(R u39 Z1987 39),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),(R Z7502 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z503,Z4773,Z503,Z503⟩,⟨Z1353,Z5718,Z1353,Z1353⟩,⟨Z2203,(R Z6532 u64 64),Z2203,Z2203⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z722,Z5036,Z722,Z722⟩,⟨(R u93 Z1529 93),Z6082,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6791 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z260,Z3875,Z260,Z260⟩,⟨Z998,Z5224,Z998,Z998⟩,⟨(R u100 Z1857 100),Z6242,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2613 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4449,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1192,Z5436,Z1192,Z1192⟩,⟨(R u120 Z2070 120),(R Z6404 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2992,(R Z7635 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u91 Z541 91),Z4808,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1411 91),(R (R Z5856 u63 63) u127 127),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2238,Z6564,Z2238,Z2238⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5079,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1627 u16 16),Z6120,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2486 u80 80),(R (R Z6935 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z285,Z4024,Z285,Z285⟩,⟨(R Z1036 u88 88),(R (R Z5284 u63 63) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1925,Z6282,Z1925,Z1925⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z429,Z4656,Z429,Z429⟩,⟨Z1218,(R (R Z5498 u63 63) u127 127),Z1218,Z1218⟩,⟨(R u109 Z2128 109),Z6438,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3088 124),(R Z7696 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z565,(R (R Z4875 u63 63) u127 127),Z565,Z565⟩,⟨(R u124 (R u91 Z1448 91) 124),Z5978,(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z6606 u116 116),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z605,Z4943,Z605,Z605⟩,⟨(R u93 Z1484 93),Z6022,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R Z6664 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z173,Z3767,Z173,Z173⟩,⟨Z930,Z5142,Z930,Z930⟩,⟨Z1730,Z6164,Z1730,Z1730⟩,⟨Z2522,Z7120,Z2522,Z2522⟩⟩,⟨⟨(R u39 Z315 39),Z4192,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1111,(R (R Z5339 u63 63) u127 127),Z1111,Z1111⟩,⟨Z1969,(R (R Z6322 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u120 Z2820 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z488,Z4753,Z488,Z488⟩,⟨Z1330,Z5599,Z1330,Z1330⟩,⟨Z2182,Z6494,Z2182,Z2182⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4974,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z6058,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R Z6747 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z979 91),Z5199,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1785,Z6204,Z1785,Z1785⟩,⟨(R Z2574 u116 116),Z7265,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z354,(R (R Z4311 u63 63) u127 127),Z354,Z354⟩,⟨(R Z1145 u88 88),(R (R Z5402 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1998 39),Z6358,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2946,(R Z7508 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z507,Z4784,Z507,Z507⟩,⟨Z1357,Z5732,Z1357,Z1357⟩,⟨Z2210,Z6540,Z2210,Z2210⟩,Z3353⟩⟩,⟨⟨⟨Z87,Z3675,Z87,Z87⟩,⟨(R Z746 u16 16),(R (R Z5050 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1552 u126 126),Z6090,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6818 u88 88),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z264,Z3879,Z264,Z264⟩,⟨Z1002,Z5236,Z1002,Z1002⟩,⟨(R u100 Z1866 100),Z6252,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2617 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,(R (R Z4468 u63 63) u127 127),Z383,Z383⟩,⟨(R Z1197 u88 88),Z5457,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6414,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7651 u64 64) u88 88),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z545,Z4821,Z545,Z545⟩,⟨Z1425,(R (R Z5894 u16 16) u80 80),Z1425,Z1425⟩,⟨Z2242,Z6574,Z2242,Z2242⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3729,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5087 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6128,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z289,Z4088,Z289,Z289⟩,⟨(R (R Z1041 u88 88) u116 116),Z5298,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1936,(R (R Z6298 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u62 Z2742 62),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4691 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1260 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2145,(R Z6454 u88 88),Z2145,Z2145⟩,⟨(R u124 Z3097 124),Z7734,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z573,Z4906,Z573,Z573⟩,⟨(R u124 Z1452 124),Z5986,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2280 124),Z6620,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z612 u80 80),(R (R Z4951 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),Z6032,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6674,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3794,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z934,Z5159,Z934,Z934⟩,⟨(R Z1736 u36 36),Z6178,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2526 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,(R (R Z4251 u63 63) u127 127),Z331,Z331⟩,⟨Z1118,Z5347,Z1118,Z1118⟩,⟨Z1973,(R (R Z6330 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u120 Z2874 120),(R (R Z7484 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z495,Z4759,Z495,Z495⟩,⟨Z1336,(R (R Z5607 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2186,Z6504,Z2186,Z2186⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z692 u16 16),(R (R Z4990 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1505 29),Z6066,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6771,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3850,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z990,Z5208,Z990,Z990⟩,⟨(R Z1817 u103 103),(R Z6212 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z360,Z4328,Z360,Z360⟩,⟨Z1151,Z5420,Z1151,Z1151⟩,⟨(R u39 Z2032 39),Z6374,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u62 Z2965 62),(R Z7533 u116 116),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z511,Z4792,Z511,Z511⟩,⟨(R u91 Z1391 91),(R (R Z5742 u63 63) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2224,(R Z6548 u116 116),Z2224,Z2224⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z771 u80 80),Z5062,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),(R Z6100 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2472,(R (R Z6828 u64 64) u88 88),Z2472,Z2472⟩⟩,⟨⟨Z270,Z3986,Z270,Z270⟩,⟨Z1006,Z5259,Z1006,Z1006⟩,⟨(R (R u100 Z1870 100) u116 116),Z6260,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R Z7419 u16 16) u80 80),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4551 u63 63) u127 127),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1203,Z5474,Z1203,Z1203⟩,⟨(R u45 Z2089 45),Z6422,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z7661 u88 88) u116 116),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R u91 Z550 91),Z4831,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1440 91),Z5954,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2255,Z6582,Z2255,Z2255⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z907,Z5096,Z907,Z907⟩,⟨(R (R Z1656 u80 80) u88 88),Z6136,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z7009,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,(R (R Z4120 u63 63) u127 127),Z293,Z293⟩,⟨(R u93 Z1076 93),Z5314,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u46 46),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2763 120),(R (R Z7441 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z465,(R (R Z4708 u63 63) u127 127),Z465,Z465⟩,⟨(R u93 Z1287 93),Z5537,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,(R Z6462 u88 88),Z2152,Z2152⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7775 u64 64),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z580,Z4915,Z580,Z580⟩,⟨(R u124 Z1457 124),Z5994,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z6630 u116 116),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z588 u16 16),Z4930,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1470 29),(R Z6008 u116 116),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z6644,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z158,Z3759,Z158,Z158⟩,⟨Z923,Z5110,Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6146 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z298,Z4136,Z298,Z298⟩,⟨Z1091,(R (R Z5326 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1957,(R (R Z6312 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u120 Z2776 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z475,Z4738,Z475,Z475⟩,⟨Z1309,(R (R Z5558 u63 63) u127 127),Z1309,Z1309⟩,⟨Z2170,(R (R Z6472 u88 88) u116 116),Z2170,Z2170⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z617 u80 80),Z4960,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6694,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3806,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z959,(R (R Z5177 u63 63) u127 127),Z959,Z959⟩,⟨(R u100 Z1753 100),Z6190,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2532 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z347,Z4260,Z347,Z347⟩,⟨Z1128,(R (R Z5372 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u39 Z1982 39),(R (R Z6342 u16 16) u80 80),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z7495 u116 116),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z500,Z4769,Z500,Z500⟩,⟨Z1348,Z5638,Z1348,Z1348⟩,⟨Z2197,Z6520,Z2197,Z2197⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z719 u80 80),(R (R Z5011 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6076,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6785 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z249,Z3868,Z249,Z249⟩,⟨Z995,Z5216,Z995,Z995⟩,⟨(R u100 Z1851 100),(R Z6232 u64 64),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2590 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z372,(R (R Z4368 u63 63) u127 127),Z372,Z372⟩,⟨Z1186,(R (R Z5430 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u100 Z2067 100),Z6390,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u124 Z2986 124),(R Z7582 u116 116),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z536 u27 27),Z4802,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1408 91),(R (R Z5810 u63 63) u127 127),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2235,Z6558,Z2235,Z2235⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5074,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z6112 u16 16) u80 80),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2483 u80 80),(R (R Z6932 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z282,Z4000,Z282,Z282⟩,⟨Z1018,Z5278,Z1018,Z1018⟩,⟨(R u109 Z1917 109),Z6276,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2687 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z406,Z4604,Z406,Z406⟩,⟨Z1212,Z5489,Z1212,Z1212⟩,⟨(R u109 Z2116 109),Z6432,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3082 124),(R (R (R Z7677 u64 64) u88 88) u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u91 Z557 91),Z4854,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1445 91),(R (R Z5970 u16 16) u80 80),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u124 Z2271 124),Z6592,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z594,Z4938,Z594,Z594⟩,⟨(R u29 Z1477 29),Z6016,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R Z6656 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z166 u36 36),Z3763,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z927,(R (R Z5126 u63 63) u127 127),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6154,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7109 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4172,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1106,Z5333,Z1106,Z1106⟩,⟨Z1966,(R (R Z6318 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u39 Z2806 39),(R (R Z7466 u16 16) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z481,(R (R Z4750 u63 63) u127 127),Z481,Z481⟩,⟨Z1323,Z5572,Z1323,Z1323⟩,⟨Z2178,(R Z6480 u88 88),Z2178,Z2178⟩,(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4970,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),Z6052,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u100 Z186 100),Z3816,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z969,Z5193,Z969,Z969⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R Z7227 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4292,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1142 u88 88),(R (R Z5389 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1989 39),Z6350,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2927 113),(R Z7503 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z504,Z4775,Z504,Z504⟩,⟨Z1354,Z5719,Z1354,Z1354⟩,⟨Z2204,Z6534,Z2204,Z2204⟩,Z3340⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z724,Z5037,Z724,Z724⟩,⟨(R u93 Z1531 93),Z6084,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z261,Z3876,Z261,Z261⟩,⟨Z999,Z5229,Z999,Z999⟩,⟨(R u100 Z1859 100),Z6244,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2614 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4452,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1193,Z5438,Z1193,Z1193⟩,⟨(R u120 Z2072 120),Z6408,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2997 u126 126),(R Z7636 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z542,(R (R Z4812 u63 63) u127 127),Z542,Z542⟩,⟨(R u91 Z1412 91),Z5874,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2239,(R Z6568 u64 64),Z2239,Z2239⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5081,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1628 u64 64),(R Z6121 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2487 u80 80),(R (R Z6936 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z286,Z4032,Z286,Z286⟩,⟨(R (R Z1037 u88 88) u116 116),Z5292,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1930,Z6284,Z1930,Z1930⟩,⟨(R u113 Z2719 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4671 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1224 u56 56),(R (R Z5502 u63 63) u127 127),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2136,Z6440,Z2136,Z2136⟩,⟨(R u124 Z3090 124),Z7705,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z567,(R (R Z4888 u63 63) u127 127),Z567,Z567⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5980,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u100 Z2277 100),(R Z6608 u116 116),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z606,Z4945,Z606,Z606⟩,⟨(R u93 Z1485 93),Z6024,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R Z6666 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u100 Z174 100),Z3773,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z931,Z5143,Z931,Z931⟩,⟨(R Z1733 u36 36),Z6170,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2523 49),(R Z7151 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4194,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1114,Z5341,Z1114,Z1114⟩,⟨Z1970,(R (R Z6324 u16 16) u80 80),Z1970,Z1970⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z489,Z4754,Z489,Z489⟩,⟨Z1332,Z5601,Z1332,Z1332⟩,⟨Z2183,Z6496,Z2183,Z2183⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4978 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z6060,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6749 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u91 Z980 91),Z5202,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1789 u36 36),Z6206,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2575,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z356,(R (R Z4312 u63 63) u127 127),Z356,Z356⟩,⟨(R Z1147 u88 88),Z5403,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1999 39),Z6362,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u62 Z2952 62),(R Z7510 u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z508,Z4785,Z508,Z508⟩,⟨Z1358,Z5733,Z1358,Z1358⟩,⟨Z2211,Z6542,Z2211,Z2211⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3677,Z88,Z88⟩,⟨(R Z747 u16 16),Z5057,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1553,Z6092,Z1553,Z1553⟩,⟨Z2466,(R Z6822 u88 88),Z2466,Z2466⟩⟩,⟨⟨Z265,Z3881,Z265,Z265⟩,⟨Z1003,Z5238,Z1003,Z1003⟩,⟨(R (R u100 Z1867 100) u116 116),Z6254,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2626 u116 116),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z386,Z4519,Z386,Z386⟩,⟨(R Z1198 u88 88),Z5458,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2076 120),Z6416,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z3028 124),(R Z7652 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4825 u63 63) u127 127),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1427,Z5902,Z1427,Z1427⟩,⟨Z2243,Z6576,Z2243,Z2243⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z883,Z5088,Z883,Z883⟩,⟨(R (R Z1632 u16 16) u64 64),Z6130,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z290,Z4104,Z290,Z290⟩,⟨(R u29 Z1044 29),(R (R Z5302 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,(R (R Z6300 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u62 Z2751 62),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z455,(R (R Z4692 u63 63) u127 127),Z455,Z455⟩,⟨(R Z1278 u27 27),Z5533,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2146,(R Z6456 u88 88),Z2146,Z2146⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7747 u64 64),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z574,Z4907,Z574,Z574⟩,⟨Z1453,Z5988,Z1453,Z1453⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6624,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z613 u80 80),Z4952,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),Z6034,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6676,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z178,Z3795,Z178,Z178⟩,⟨Z936,Z5160,Z936,Z936⟩,⟨Z1737,Z6182,Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z332,(R (R Z4252 u63 63) u127 127),Z332,Z332⟩,⟨Z1119,(R (R Z5351 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1974,(R (R Z6332 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u120 Z2880 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z496,Z4761,Z496,Z496⟩,⟨Z1341,Z5620,Z1341,Z1341⟩,⟨Z2187,Z6508,Z2187,Z2187⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z5003,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1506 29),Z6068,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6779 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z991,Z5209,Z991,Z991⟩,⟨(R u100 Z1845 100),Z6216,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2579 49),(R Z7332 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z363,Z4334,Z363,Z363⟩,⟨Z1154,Z5422,Z1154,Z1154⟩,⟨(R u39 Z2034 39),(R Z6378 u116 116),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z2970 u60 60),(R Z7553 u116 116),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z512,Z4793,Z512,Z512⟩,⟨(R u91 Z1394 91),(R (R Z5746 u63 63) u127 127),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2229,Z6550,Z2229,Z2229⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z772 u80 80),Z5064,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6102,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2473,Z6831,Z2473,Z2473⟩⟩,⟨⟨Z275,Z3988,Z275,Z275⟩,⟨Z1007,Z5261,Z1007,Z1007⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6262,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2652 u36 36) u60 60),(R (R Z7421 u16 16) u80 80),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4552 u63 63) u127 127),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1204,Z5475,Z1204,Z1204⟩,⟨(R u45 Z2095 45),Z6424,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7666 u64 64) u88 88),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z551,Z4833,Z551,Z551⟩,⟨(R u91 Z1441 91),Z5956,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6584,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z908,Z5097,Z908,Z908⟩,⟨(R (R Z1657 u80 80) u88 88),Z6138,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z7021 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z294,Z4126,Z294,Z294⟩,⟨(R u93 Z1077 93),Z5316,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u46 46),(R (R Z6306 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2764 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z466,Z4733,Z466,Z466⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5541 u63 63) u127 127),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2156,(R Z6464 u88 88),Z2156,Z2156⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7807 u64 64) u116 116),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z581,Z4916,Z581,Z581⟩,⟨(R u124 Z1458 124),Z5996,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2287 124),(R Z6632 u116 116),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z590 u16 16),Z4931,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1473 29),Z6010,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6648,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z162,Z3760,Z162,Z162⟩,⟨Z924,(R (R Z5114 u63 63) u127 127),Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6148 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z299,Z4156,Z299,Z299⟩,⟨Z1095,Z5327,Z1095,Z1095⟩,⟨Z1961,(R (R Z6313 u16 16) u80 80),Z1961,Z1961⟩,⟨Z2779,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z476,Z4740,Z476,Z476⟩,⟨Z1311,Z5566,Z1311,Z1311⟩,⟨Z2171,(R Z6474 u88 88),Z2171,Z2171⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z618,Z4961,Z618,Z618⟩,⟨(R u93 Z1494 93),Z6046,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6696,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u100 Z183 100),Z3810,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z960 u27 27),Z5178,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1755,Z6192,Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4278,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1138,Z5383,Z1138,Z1138⟩,⟨(R u39 Z1983 39),(R (R Z6344 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),Z7497,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z501,Z4770,Z501,Z501⟩,⟨Z1349,(R (R Z5642 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z720 u80 80),Z5023,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),(R Z6078 u116 116),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R (R Z6786 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z251,Z3873,Z251,Z251⟩,⟨Z996,Z5217,Z996,Z996⟩,⟨(R u100 Z1853 100),(R (R Z6236 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2591 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4388,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1187,Z5432,Z1187,Z1187⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6394,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u124 Z2987 124),(R Z7611 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z538 u27 27),Z4804,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u91 Z1409 91),(R (R Z5842 u63 63) u127 127),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2236,Z6560,Z2236,Z2236⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5075,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z6114,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),(R (R Z6933 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z283,Z4013,Z283,Z283⟩,⟨Z1023,Z5279,Z1023,Z1023⟩,⟨(R Z1920 u103 103),Z6278,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2705 u61 61),(R (R (R Z7426 u16 16) u80 80) u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4619 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1213,(R (R Z5493 u63 63) u127 127),Z1213,Z1213⟩,⟨(R u109 Z2121 109),Z6434,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3084 124),(R (R Z7684 u64 64) u88 88),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4858 u63 63) u127 127),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u124 (R u91 Z1446 91) 124),(R (R Z5972 u16 16) u80 80),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2272,(R Z6600 u64 64),Z2272,Z2272⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z595,Z4939,Z595,Z595⟩,⟨(R u29 Z1480 29),Z6018,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2318 109),(R Z6658 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z167 u36 36),Z3764,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z928,Z5139,Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6156,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7111 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4187 u63 63) u127 127),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1107,Z5334,Z1107,Z1107⟩,⟨Z1967,(R (R Z6320 u16 16) u80 80),Z1967,Z1967⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z483,Z4751,Z483,Z483⟩,⟨Z1327,(R (R Z5576 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2179,(R Z6484 u88 88),Z2179,Z2179⟩,(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4972,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1498 93),(R Z6054 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2381 u126 126),(R Z6736 u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u100 Z187 100),Z3817,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u91 Z970 91),Z5195,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u39 Z1782 39),Z6200,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2557 113),(R Z7231 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4309 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1143 u88 88),Z5397,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1994 39),(R Z6354 u88 88),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u113 Z2933 113),(R Z7505 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z505,Z4777,Z505,Z505⟩,⟨Z1355,Z5720,Z1355,Z1355⟩,⟨Z2206,Z6536,Z2206,Z2206⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z741,(R (R Z5041 u63 63) u127 127),Z741,Z741⟩,⟨(R u93 Z1532 93),Z6086,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6794 u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z262,Z3877,Z262,Z262⟩,⟨Z1000,Z5230,Z1000,Z1000⟩,⟨(R u100 Z1862 100),(R Z6246 u88 88),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2615 113),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4465 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1195 u88 88),(R (R Z5442 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6410,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z2999,(R (R Z7637 u88 88) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z543,Z4815,Z543,Z543⟩,⟨Z1413,Z5886,Z1413,Z1413⟩,⟨Z2240,Z6570,Z2240,Z2240⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5082,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6122 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z287,(R (R Z4047 u63 63) u127 127),Z287,Z287⟩,⟨(R (R Z1038 u88 88) u116 116),Z5293,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1931,Z6288,Z1931,Z1931⟩,⟨Z2731,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4672 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1225 u56 56),Z5510,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2138,Z6442,Z2138,Z2138⟩,⟨(R u124 Z3091 124),(R Z7706 u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z568,(R (R Z4893 u63 63) u127 127),Z568,Z568⟩,⟨Z1450,(R Z5982 u88 88),Z1450,Z1450⟩,⟨(R u124 Z2278 124),Z6614,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z607,Z4946,Z607,Z607⟩,⟨(R u93 Z1486 93),(R Z6028 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z6668 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z175,Z3774,Z175,Z175⟩,⟨Z932,(R (R Z5147 u63 63) u127 127),Z932,Z932⟩,⟨(R Z1734 u36 36),Z6172,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2524 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z328,Z4196,Z328,Z328⟩,⟨Z1116,Z5343,Z1116,Z1116⟩,⟨Z1971,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1971,Z1971⟩,⟨(R u120 Z2868 120),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z491,Z4755,Z491,Z491⟩,⟨Z1333,Z5602,Z1333,Z1333⟩,⟨Z2184,Z6498,Z2184,Z2184⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4980,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z6062,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R Z6752 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3842,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z985,Z5203,Z985,Z985⟩,⟨(R u100 Z1799 100),Z6208,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2576 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,Z4314,Z357,Z357⟩,⟨Z1148,(R (R Z5407 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u39 Z2001 39),Z6366,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u62 Z2953 62),(R (R Z7511 u64 64) u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z509,Z4788,Z509,Z509⟩,⟨Z1359,(R (R Z5737 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2212,Z6544,Z2212,Z2212⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z748 u16 16),Z5058,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),Z6094,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,(R (R Z6823 u88 88) u116 116),Z2467,Z2467⟩⟩,⟨⟨Z267,Z3976,Z267,Z267⟩,⟨Z1004,Z5242,Z1004,Z1004⟩,⟨(R (R u100 Z1868 100) u116 116),Z6256,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z7412 u16 16) u80 80),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z392,Z4536,Z392,Z392⟩,⟨(R Z1199 u88 88),Z5459,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,Z6418,Z2083,Z2083⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R Z7654 u88 88) u116 116),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z547,Z4827,Z547,Z547⟩,⟨Z1430,Z5942,Z1430,Z1430⟩,⟨Z2246,(R Z6578 u116 116),Z2246,Z2246⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z894,Z5091,Z894,Z894⟩,⟨(R (R Z1653 u80 80) u88 88),Z6132,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,(R (R Z4117 u63 63) u127 127),Z291,Z291⟩,⟨Z1065,(R (R Z5306 u63 63) u127 127),Z1065,Z1065⟩,⟨Z1940,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1940,Z1940⟩,⟨(R u62 Z2754 62),(R (R Z7437 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z459,(R (R Z4706 u63 63) u127 127),Z459,Z459⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5535,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2150,(R Z6458 u88 88),Z2150,Z2150⟩,⟨(R u124 (R Z3100 u116 116) 124),Z7750,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z575,Z4910,Z575,Z575⟩,⟨(R u124 Z1454 124),Z5990,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u100 Z2283 100),(R Z6626 u64 64),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z614 u80 80),Z4955,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),Z6036,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6680,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z179,Z3797,Z179,Z179⟩,⟨Z955,(R (R Z5164 u63 63) u127 127),Z955,Z955⟩,⟨(R u100 Z1749 100),Z6184,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2528 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z334,Z4254,Z334,Z334⟩,⟨Z1120,Z5364,Z1120,Z1120⟩,⟨Z1975,(R (R Z6334 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z7489 u88 88),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z497,Z4763,Z497,Z497⟩,⟨Z1342,(R (R Z5624 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2188,(R Z6512 u116 116),Z2188,Z2188⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z5005,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6070,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2409 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z992,Z5211,Z992,Z992⟩,⟨(R u100 Z1846 100),Z6218,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2587 49),(R Z7335 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z365,Z4336,Z365,Z365⟩,⟨Z1155,Z5424,Z1155,Z1155⟩,⟨(R u39 Z2039 39),Z6382,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2975 124),(R Z7567 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z516,(R (R Z4798 u63 63) u127 127),Z516,Z516⟩,⟨(R u91 Z1395 91),(R (R Z5801 u63 63) u127 127),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2230,Z6552,Z2230,Z2230⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3688,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z773 u80 80),Z5066,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z6106,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2475,Z6856,Z2475,Z2475⟩⟩,⟨⟨Z276,Z3990,Z276,Z276⟩,⟨Z1008,Z5262,Z1008,Z1008⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6268,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4596,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1206,Z5476,Z1206,Z1206⟩,⟨(R u45 Z2096 45),(R Z6426 u116 116),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u91 Z3041 91),(R (R Z7672 u64 64) u88 88),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4837 u63 63) u127 127),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1442 91),Z5962,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R (R Z2268 u36 36) u60 60),Z6586,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3741,Z141,Z141⟩,⟨Z920,(R (R Z5101 u63 63) u127 127),Z920,Z920⟩,⟨(R (R Z1658 u80 80) u88 88),Z6140,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z295,Z4128,Z295,Z295⟩,⟨(R u93 Z1082 93),Z5318,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u46 46),(R (R Z6308 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2770,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z470,Z4734,Z470,Z470⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5552,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2158 u46 46),(R Z6466 u88 88),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨Z585,(R (R Z4920 u63 63) u127 127),Z585,Z585⟩,⟨(R u124 Z1459 124),Z6000,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6636,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35654 ok35654)
