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
private def s10717 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1777753) (lf 85768350122012) (lf 1106053)) (node (lf 99516339658901) (lf 3391803) (lf 7822338327135587500096) (lf 99516339658901)) (node (lf 4362461229) (lf 107213658374184) (lf 4362461229) (lf 4362461229)) (node (lf 864795044384964764) (lf 702645106767003672) (lf 864795044384964764) (lf 864795044384964764))) (node (node (lf 11208351879) (lf 133056209371298) (lf 864790088797028382) (lf 11208351879)) (node (lf 48929945346069) (lf 3391835) (lf 114359142055956) (lf 48929945346069)) (node (lf 64325255864341) (lf 918841539252813888) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295867589) (lf 774702704563159064) (lf 14295867589) (lf 14295867589))) (node (node (lf 86321394720907) (lf 16443662517) (lf 810742494416715820) (lf 86321394720907)) (node (lf 103364630315148) (lf 3506557) (lf 103364630315148) (lf 103364630315148)) (node (lf 12416622745) (lf 702640708720492560) (lf 12416622745) (lf 12416622745)) (node (lf 129756332400836) (lf 918817892639277080) (lf 129756332400836) (lf 129756332400836))) (node (node (lf 79174434898054) (lf 3424537) (lf 98962489376814) (lf 79174434898054)) (node (lf 8412526040113556504708) (lf 918841536568459288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12617924778) (lf 7084324422609508073488) (lf 12617924778) (lf 12617924778)) (node (lf 5839167571) (lf 7084324429206577840156) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 1138823) (lf 53332287332377) (lf 810742494416699422) (lf 1138823)) (node (lf 7822122132367603810436) (lf 3408193) (lf 105559559422016) (lf 7822122132367603810436)) (node (lf 4362461201) (lf 954870334661230632) (lf 4362461201) (lf 4362461201)) (node (lf 1581121) (lf 702645111196188696) (lf 1581121) (lf 1581121))) (node (node (lf 92918464454791) (lf 15369543845) (lf 98962489376798) (lf 92918464454791)) (node (lf 10330573028832560988168) (lf 3440993) (lf 108861718052886) (lf 10330573028832560988168)) (node (lf 9002857885867424759972) (lf 954875284275494988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 972891882010476680) (lf 918817891967942680) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 112710479126669) (lf 1103514964915290292) (lf 7822230229749414133804) (lf 112710479126669)) (node (lf 1288063580368977934) (lf 107212047630352) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1515673) (lf 7526974222785304559632) (lf 1515673) (lf 1515673)) (node (lf 129756131000460) (lf 774704900767727644) (lf 129756131000460) (lf 129756131000460))) (node (node (lf 1187857) (lf 3490077) (lf 105559559241774) (lf 1187857)) (node (lf 101166412497032) (lf 878307490923020316) (lf 101166412497032) (lf 101166412497032)) (node (lf 4094074925) (lf 864770297587679248) (lf 4094074925) (lf 4094074925)) (node (lf 48933972254741) (lf 864776894657445916) (lf 48933972254741) (lf 48933972254741)))) (node (node (node (lf 1597579) (lf 1777817) (lf 94563771711518) (lf 1597579)) (node (lf 1237015) (lf 3547567) (lf 1146892) (lf 1237015)) (node (lf 4362412049) (lf 107213927219244) (lf 4362412049) (lf 4362412049)) (node (lf 12953551032) (lf 864774695634059288) (lf 12953551032) (lf 12953551032))) (node (node (lf 11342585993) (lf 7315497005) (lf 105559559241758) (lf 11342585993)) (node (lf 972878684850667656) (lf 3178857) (lf 134154915053656) (lf 972878684850667656)) (node (lf 11946737814) (lf 13087014998) (lf 11946737814) (lf 11946737814)) (node (lf 118761216049288) (lf 7084360455804573614104) (lf 118761216049288) (lf 118761216049288))) (node (node (lf 7527046286980976582794) (lf 1769656) (lf 7822284272944942678060) (lf 7527046286980976582794)) (node (lf 1351843) (lf 918841536031588368) (lf 1351843) (lf 1351843)) (node (lf 12953526441) (lf 79167924453392) (lf 12953526441) (lf 12953526441)) (node (lf 6510223437) (lf 918820090991067164) (lf 6510223437) (lf 6510223437))) (node (node (lf 114358941221000) (lf 3440927) (lf 116554675683374) (lf 114358941221000)) (node (lf 94569476931722) (lf 107212853477404) (lf 94569476931722) (lf 94569476931722)) (node (lf 499757) (lf 7084360451406527102992) (lf 499757) (lf 499757)) (node (lf 12544308436063486623764) (lf 85768349794332) (lf 12544308436063486623764) (lf 12544308436063486623764)))) (node (node (node (lf 4630814725) (lf 23623114840) (lf 112155286683678) (lf 4630814725)) (node (lf 10268893319) (lf 3244369) (lf 108861181181966) (lf 10268893319)) (node (lf 1466515) (lf 13087014958) (lf 1466515) (lf 1466515)) (node (lf 1614019) (lf 83569326407704) (lf 1614019) (lf 1614019))) (node (node (lf 24740957921293) (lf 2007157) (lf 810740295393460264) (lf 24740957921293)) (node (lf 156134677913612) (lf 3375485) (lf 156134677913612) (lf 156134677913612)) (node (lf 35737953443865) (lf 6641512492847125954576) (lf 35737953443865) (lf 35737953443865)) (node (lf 59928820162629) (lf 7822284261949826400280) (lf 59928820162629) (lf 59928820162629))) (node (node (lf 25840603766799) (lf 208914994790460) (lf 864790088797028398) (lf 25840603766799)) (node (lf 29140078370853) (lf 878287699444989976) (lf 29140078370853) (lf 29140078370853)) (node (lf 516147) (lf 954842291477135376) (lf 516147) (lf 516147)) (node (lf 1712333) (lf 756690505076899868) (lf 1712333) (lf 1712333))) (node (node (lf 46732801155093) (lf 3195187) (lf 864790090273521716) (lf 46732801155093)) (node (lf 846771849111306380) (lf 112163272884254) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12953559197) (lf 7822284257551779889168) (lf 12953559197) (lf 12953559197)) (node (lf 1098997070629994644) (lf 7822284264148849655836) (lf 1098997070629994644) (lf 1098997070629994644))))) (node (node (node (node (lf 1138821) (lf 53332287348821) (lf 774711497837576222) (lf 1138821)) (node (lf 117108525703317) (lf 3506491) (lf 918839882871832640) (lf 117108525703317)) (node (lf 3154485265) (lf 878300894658461736) (lf 3154485265) (lf 3154485265)) (node (lf 4362592303) (lf 6346382606463792283672) (lf 4362592303) (lf 4362592303))) (node (node (lf 13355835527) (lf 7315693637) (lf 918833285130780702) (lf 13355835527)) (node (lf 48932092846103) (lf 3318163) (lf 134150351650836) (lf 48932092846103)) (node (lf 93091568025198314593337364) (lf 954870336271843392) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117111747289221) (lf 774702705234247704) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 112710479093899) (lf 16443547861) (lf 864785690750468140) (lf 112710479093899)) (node (lf 157232243326990) (lf 3539325) (lf 157232243326990) (lf 157232243326990)) (node (lf 1515701) (lf 6346382602065745772560) (lf 1515701) (lf 1515701)) (node (lf 114362968211596) (lf 918817893310365720) (lf 114362968211596) (lf 114362968211596))) (node (node (lf 9664848010) (lf 3375389) (lf 918839882200645678) (lf 9664848010)) (node (lf 92370185240710) (lf 107212585041944) (lf 92370185240710) (lf 92370185240710)) (node (lf 4362575925) (lf 7527046280379342618640) (lf 4362575925) (lf 4362575925)) (node (lf 1744981) (lf 7527046286976412385308) (lf 1744981) (lf 1744981)))) (node (node (node (lf 1335431) (lf 1777877) (lf 864785690750451742) (lf 1335431)) (node (lf 7822230220957885309074) (lf 3440961) (lf 954875276960628812) (lf 7822230220957885309074)) (node (lf 4362444841) (lf 107213658783784) (lf 4362444841) (lf 4362444841)) (node (lf 1441187619047702584) (lf 774702701744472088) (lf 1441187619047702584) (lf 1441187619047702584))) (node (node (lf 92918464454789) (lf 2949160) (lf 918839882200645662) (lf 92918464454789)) (node (lf 10330573028832560971784) (lf 3490145) (lf 114360215797796) (lf 10330573028832560971784)) (node (lf 9002857885867424759956) (lf 112163272966220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114362498449544) (lf 954846689523777560) (lf 114362498449544) (lf 114362498449544))) (node (node (lf 112711552868493) (lf 1999064) (lf 810742496698466348) (lf 112711552868493)) (node (lf 303139) (lf 107212047761424) (lf 303139) (lf 303139)) (node (lf 12953526453) (lf 7822122127965194256400) (lf 12953526453) (lf 12953526453)) (node (lf 5436432455) (lf 85764994220060) (lf 5436432455) (lf 5436432455))) (node (node (lf 79724123619464) (lf 3522845) (lf 954875276826345518) (lf 79724123619464)) (node (lf 3154485291) (lf 918841536836894748) (lf 3154485291) (lf 3154485291)) (node (lf 4094074909) (lf 954842291477266448) (lf 4094074909) (lf 4094074909)) (node (lf 64327403610133) (lf 918820090991198236) (lf 64327403610133) (lf 64327403610133)))) (node (node (node (lf 1335443) (lf 23220338762) (lf 94564442800158) (lf 1335443)) (node (lf 47830836387863) (lf 3227973) (lf 114358605185036) (lf 47830836387863)) (node (lf 11289920812058490978322) (lf 107215269134382) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1581244) (lf 918817891967811608) (lf 1581244) (lf 1581244))) (node (node (lf 11342651529) (lf 15906480301) (lf 954875276826345502) (lf 11342651529)) (node (lf 972878684850651272) (lf 3252619) (lf 1769560) (lf 972878684850651272)) (node (lf 1515577) (lf 684626310210977808) (lf 1515577) (lf 1515577)) (node (lf 630859) (lf 7527082313574408159256) (lf 630859) (lf 630859))) (node (node (lf 7527046286980775231620) (lf 16376332472) (lf 864785692227010604) (lf 7527046286980775231620)) (node (lf 1368227) (lf 954870333050617872) (lf 1368227) (lf 1368227)) (node (lf 12953526425) (lf 810727101253795856) (lf 12953526425) (lf 12953526425)) (node (lf 6510223377) (lf 85767678574620) (lf 6510223377) (lf 6510223377))) (node (node (lf 1220629) (lf 3490079) (lf 6443155502) (lf 1220629)) (node (lf 1417261) (lf 107213926793246) (lf 1417261) (lf 1417261)) (node (lf 499741) (lf 7527082309176361648144) (lf 499741) (lf 499741)) (node (lf 134154915848388) (lf 7084360458003596869660) (lf 134154915848388) (lf 134154915848388)))) (node (node (node (lf 13221798021) (lf 23623114832) (lf 116553870065694) (lf 13221798021)) (node (lf 83573018345606) (lf 3391829) (lf 1163278) (lf 83573018345606)) (node (lf 1482805) (lf 878307492533633076) (lf 1482805) (lf 1482805)) (node (lf 1630403) (lf 6641602569237720039448) (lf 1630403) (lf 1630403))) (node (node (lf 42333143965709) (lf 7852679253) (lf 92364748472360) (lf 42333143965709)) (node (lf 103364630315148) (lf 3391869) (lf 103364630315148) (lf 103364630315148)) (node (lf 1405154423310975000) (lf 7526956208386795044880) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 44535388872717) (lf 864774697110732824) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 2080514063) (lf 3187075) (lf 918833285130780718) (lf 2080514063)) (node (lf 88255274378863047984037892) (lf 107212584501272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1414164371881738282) (lf 79170608807952) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 14027432081) (lf 756690505747988508) (lf 14027432081) (lf 14027432081))) (node (node (lf 46732801187861) (lf 3424565) (lf 864790090944610356) (lf 46732801187861)) (node (lf 1062952877763674276) (lf 13086933022) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12685058221) (lf 864770299735310352) (lf 12685058221) (lf 12685058221)) (node (lf 5839151175) (lf 864776896133988380) (lf 5839151175) (lf 5839151175))))) (node (node (node (node (lf 1204357) (lf 48934106603545) (lf 92362064068638) (lf 1204357)) (node (lf 117110136348821) (lf 3522875) (lf 954868679890862144) (lf 117110136348821)) (node (lf 4362461225) (lf 878307491728326696) (lf 4362461225) (lf 4362461225)) (node (lf 4362592287) (lf 702645107840745496) (lf 4362592287) (lf 4362592287))) (node (node (lf 11208417415) (lf 6778560549) (lf 954862082686615582) (lf 11208417415)) (node (lf 48932092846101) (lf 3375457) (lf 1212436) (lf 48932092846101)) (node (lf 93091568025198314593222676) (lf 107215269314624) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 13356253318) (lf 810731499300438040) (lf 13356253318) (lf 13356253318))) (node (node (lf 86321394720901) (lf 16443547829) (lf 7084360466799689891884) (lf 86321394720901)) (node (lf 157234323775510) (lf 3383707) (lf 157234323775510) (lf 157234323775510)) (node (lf 1581241) (lf 702640709794234384) (lf 1581241) (lf 1581241)) (node (lf 1062963875027648652) (lf 954846690329395224) (lf 1062963875027648652) (lf 1062963875027648652))) (node (node (lf 9664848006) (lf 3391773) (lf 954868679756480558) (lf 9664848006)) (node (lf 1384489) (lf 107212852936732) (lf 1384489) (lf 1384489)) (node (lf 4362575901) (lf 7822194185559232315408) (lf 4362575901) (lf 4362575901)) (node (lf 64327135158293) (lf 774704903586414620) (lf 64327135158293) (lf 64327135158293)))) (node (node (node (lf 1597575) (lf 14564368537) (lf 918828887084204062) (lf 1597575)) (node (lf 7822230218758660702340) (lf 3506497) (lf 114358336749576) (lf 7822230218758660702340)) (node (lf 3020234769) (lf 107213926809644) (lf 3020234769) (lf 3020234769)) (node (lf 12953551032) (lf 83565970964504) (lf 12953551032) (lf 12953551032))) (node (node (lf 92919001391241) (lf 1941613) (lf 954868679756480542) (lf 92919001391241)) (node (lf 101715094446217) (lf 3514795) (lf 114362363281476) (lf 101715094446217)) (node (lf 12349489318) (lf 112163273048140) (lf 12349489318) (lf 12349489318)) (node (lf 118760544960648) (lf 83568655450136) (lf 118760544960648) (lf 118760544960648))) (node (node (lf 112710479093893) (lf 1999032) (lf 810742497369554988) (lf 112710479093893)) (node (lf 352291) (lf 878300893047848976) (lf 352291) (lf 352291)) (node (lf 12416622761) (lf 702640713149677584) (lf 12416622761) (lf 12416622761)) (node (lf 183623811153990) (lf 810733698323562524) (lf 183623811153990) (lf 183623811153990))) (node (node (lf 114358941237388) (lf 3359007) (lf 112155958018094) (lf 114358941237388)) (node (lf 90068884478223274941366282) (lf 954870333855924252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 499765) (lf 79170608939024) (lf 499765) (lf 499765)) (node (lf 64327135043605) (lf 954848888547033116) (lf 64327135043605) (lf 64327135043605)))) (node (node (node (lf 1597587) (lf 193520556769360) (lf 98959536537630) (lf 1597587)) (node (lf 47830836371475) (lf 3293509) (lf 82472901722126) (lf 47830836371475)) (node (lf 1482931) (lf 112163272884270) (lf 1482931) (lf 1482931)) (node (lf 1581240) (lf 954846689523646488) (lf 1581240) (lf 1581240))) (node (node (lf 2885804043) (lf 1933520) (lf 112155958018078) (lf 2885804043)) (node (lf 1286173) (lf 3449251) (lf 114362363281476) (lf 1286173)) (node (lf 35737953542185) (lf 6346364587667236257808) (lf 35737953542185) (lf 35737953542185)) (node (lf 1679437) (lf 810731502253277208) (lf 1679437) (lf 1679437))) (node (node (lf 7527046286980976582788) (lf 25502318652) (lf 954857685445673004) (lf 7527046286980976582788)) (node (lf 1400995) (lf 107212048089104) (lf 1400995) (lf 1400995)) (node (lf 12416524441) (lf 864770297587548176) (lf 12416524441) (lf 12416524441)) (node (lf 53331750395921) (lf 85768349663260) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 29139004497941) (lf 3309861) (lf 7527136372163099492404) (lf 29139004497941)) (node (lf 7315234859) (lf 13086605342) (lf 7315234859) (lf 7315234859)) (node (lf 12953559221) (lf 810727104206766096) (lf 12953559221) (lf 12953559221)) (node (lf 118761551593620) (lf 810733701276532764) (lf 118761551593620) (lf 118761551593620)))) (node (node (node (lf 13355786375) (lf 1876163) (lf 5771739166) (lf 13355786375)) (node (lf 1253401) (lf 3424597) (lf 90169885884436) (lf 1253401)) (node (lf 64325255864371) (lf 918841538447507508) (lf 64325255864371) (lf 64325255864371)) (node (lf 11953940561512599404548) (lf 7084324427007554584600) (lf 11953940561512599404548) (lf 11953940561512599404548))) (node (node (lf 42334217707533) (lf 7852433461) (lf 92365419561000) (lf 42334217707533)) (node (lf 12617752724) (lf 3416479) (lf 12617752724) (lf 12617752724)) (node (lf 12953526453) (lf 7822104113566684741648) (lf 12953526453) (lf 12953526453)) (node (lf 59928820162573) (lf 864774697781821464) (lf 59928820162573) (lf 59928820162573))) (node (node (lf 3154255887) (lf 3514795) (lf 954862082686615598) (lf 3154255887)) (node (lf 99517413531813) (lf 107212584632344) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548467) (lf 79171279896592) (lf 1548467) (lf 1548467)) (node (lf 14027432081) (lf 774704900902060060) (lf 14027432081) (lf 14027432081))) (node (node (lf 99516339626131) (lf 3211577) (lf 918833285802065972) (lf 99516339626131)) (node (lf 1062952877763674252) (lf 13087014942) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12685058205) (lf 7822338300747308433424) (lf 12685058205) (lf 12685058205)) (node (lf 5839151127) (lf 864776896805077020) (lf 5839151127) (lf 5839151127))))) (node (node (node (node (lf 1597573) (lf 53332287348761) (lf 94561087356958) (lf 1597573)) (node (lf 6641530511650192507012) (lf 3375425) (lf 954868680561950784) (lf 6641530511650192507012)) (node (lf 3154452497) (lf 918841537642201128) (lf 3154452497) (lf 3154452497)) (node (lf 4228243487) (lf 7822122132363240767512) (lf 4228243487) (lf 4228243487))) (node (node (lf 1122313) (lf 16443547813) (lf 98961818288158) (lf 1122313)) (node (lf 10330573028832560988180) (lf 3408225) (lf 7969930269934786052116) (lf 10330573028832560988180)) (node (lf 6936804533563976614036) (lf 107215269396544) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118761216065732) (lf 864774695634190360) (lf 118761216065732) (lf 118761216065732))) (node (node (lf 95118293082253) (lf 16443416757) (lf 7527082324569524437036) (lf 95118293082253)) (node (lf 157234323775502) (lf 878285499884830736) (lf 157234323775502) (lf 157234323775502)) (node (lf 1515689) (lf 7084252365015470014480) (lf 1515689) (lf 1515689)) (node (lf 129756332400780) (lf 83569326866456) (lf 129756332400780) (lf 129756332400780))) (node (node (lf 9597698182) (lf 3440925) (lf 105558888153134) (lf 9597698182)) (node (lf 2751766537) (lf 878294296783290396) (lf 2751766537) (lf 2751766537)) (node (lf 532541) (lf 810727101253926928) (lf 532541) (lf 532541)) (node (lf 64327403610181) (lf 810733698323693596) (lf 64327403610181) (lf 64327403610181)))) (node (node (node (lf 1204363) (lf 14564368537) (lf 954857684640038942) (lf 1204363)) (node (lf 7822230220957885309060) (lf 3522881) (lf 78074720927756) (lf 7822230220957885309060)) (node (lf 4362444817) (lf 918841537910636588) (lf 4362444817) (lf 4362444817)) (node (lf 12953551032) (lf 810731499300306968) (lf 12953551032) (lf 12953551032))) (node (node (lf 10268844169) (lf 7315742797) (lf 105558888153118) (lf 10268844169)) (node (lf 972878684850667668) (lf 3539297) (lf 134153572876356) (lf 972878684850667668)) (node (lf 12349489302) (lf 116561319559252) (lf 12349489302) (lf 12349489302)) (node (lf 118761216065672) (lf 83569326538776) (lf 118761216065672) (lf 118761216065672))) (node (node (lf 112711552966797) (lf 16376332472) (lf 7527136367765052981292) (lf 112711552966797)) (node (lf 417827) (lf 878307490117713936) (lf 417827) (lf 417827)) (node (lf 12416622745) (lf 774698303697960976) (lf 12416622745) (lf 12416622745)) (node (lf 1712209) (lf 864776894657314844) (lf 1712209) (lf 1712209))) (node (node (lf 114358941237384) (lf 3408159) (lf 116554004594734) (lf 114358941237384)) (node (lf 11611234443) (lf 107212853395484) (lf 11611234443) (lf 11611234443)) (node (lf 4094009373) (lf 79171280027664) (lf 4094009373) (lf 4094009373)) (node (lf 12544182333624451366932) (lf 85767678705692) (lf 12544182333624451366932) (lf 12544182333624451366932)))) (node (node (node (lf 7158066364012550996100) (lf 193520556769360) (lf 105557411610654) (lf 7158066364012550996100)) (node (lf 10268893331) (lf 3359055) (lf 101164599672846) (lf 10268893331)) (node (lf 16308936883) (lf 13086933038) (lf 16308936883) (lf 16308936883)) (node (lf 565315) (lf 83568655319064) (lf 565315) (lf 565315))) (node (node (lf 1155085) (lf 16376553650) (lf 116554004594718) (lf 1155085)) (node (lf 156134677913620) (lf 3219847) (lf 118760409858116) (lf 156134677913620)) (node (lf 35737953542169) (lf 684626311284719632) (lf 35737953542169) (lf 35737953542169)) (node (lf 59928551710733) (lf 7527136356769936703512) (lf 59928551710733) (lf 59928551710733))) (node (node (lf 1171471) (lf 25502253116) (lf 94564443144236) (lf 1171471)) (node (lf 1466531) (lf 107212048171024) (lf 1466531) (lf 1466531)) (node (lf 516157) (lf 918813493921300496) (lf 516157) (lf 516157)) (node (lf 1513262256791060496) (lf 6346436651858344083484) (lf 1513262256791060496) (lf 1513262256791060496))) (node (node (lf 46731190542357) (lf 3162411) (lf 7822284277342989189172) (lf 46731190542357)) (node (lf 7315234829) (lf 107215269134366) (lf 7315234829) (lf 7315234829)) (node (lf 12953559213) (lf 7527136352371890192400) (lf 12953559213) (lf 12953559213)) (node (lf 134154915848340) (lf 7527136358968959959068) (lf 134154915848340) (lf 134154915848340)))) (node (node (node (lf 10134610055) (lf 1990851) (lf 6442827806) (lf 10134610055)) (node (lf 31337759301653) (lf 3359067) (lf 107762072190996) (lf 31337759301653)) (node (lf 64324987412501) (lf 107214464090164) (lf 64324987412501) (lf 64324987412501)) (node (lf 11953940565910645915652) (lf 7822194189957278826520) (lf 11953940565910645915652) (lf 11953940565910645915652))) (node (node (lf 42334217805837) (lf 16443662549) (lf 864783493874843688) (lf 42334217805837)) (node (lf 12617752716) (lf 3441021) (lf 12617752716) (lf 12617752716)) (node (lf 12416622761) (lf 684626314640162832) (lf 12416622761) (lf 12416622761)) (node (lf 59928551661581) (lf 7822338305145354944536) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 3154370575) (lf 3547567) (lf 98961818288174) (lf 3154370575)) (node (lf 8412490009117514285188) (lf 878307490654584856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1466539) (lf 6641602564839673528336) (lf 1466539) (lf 1466539)) (node (lf 1712273) (lf 6641602571436743295004) (lf 1712273) (lf 1712273))) (node (node (lf 117108525670547) (lf 3359035) (lf 954862083492184116) (lf 117108525670547)) (node (lf 3154468879) (lf 878296496611885096) (lf 3154468879) (lf 3154468879)) (node (lf 12684992669) (lf 954842292282884112) (lf 12684992669) (lf 12684992669)) (node (lf 5839052823) (lf 954848889352650780) (lf 5839052823) (lf 5839052823))))))
set_option maxRecDepth 524288 in
private def p10717 : Prog := (q (q (ReplayFast.packedGroup 6 0x15600c8199095900660b981e9003201540dcc2010422082c19882e3065e078421f807704ce036c0f7405583d2080402a81bd037101560f4820100aa06e6153821880ab073c0cc825b01a200dc15d84e1045a07140f481c10097049c10882e0803307a40dc81cf0032012c02a82a7057613840cc825b01a200dc11681c50383082c194405584020862025c1c1065900660dc81e90402073c0b980b5043a066c00a80070332078c15c81ed054e084410c8089065a10f41718069087e01dc13582c309c208b40258055003206ac01880df093910f616b817f063d06f60b9825b057606f4068419d84b60aec0ce80fa83d3073c15941bb844607ca0dcc1bb037207a20f6c25b057603ec0f681a4844707d411c807304d107060cc81c1038608b401b81e9887a13820f3c1e703d209a20ebc1d7093e079c25141d783d607a425740558372088c02a81d68a23016c0e98220811f023c0d241f1840608620cfc1f1033e085a287c0ed09ba03e2286c1430989142e0a1811682e305c412a450989960f82283c4dd0975097612e84ca897b061407c415f829a03440af84bc81970614065448d82de02da042c17d0109039e073848c8a0b059405c45038a060ee410384848a07082410183ba8a030d3c1a0815506ad13fe01d83c889fb102c0aa83ce85370a6c061405380a601c227dc133031508fe14d80c4807300f401c83d08443061410d826d018d04660c3829e81ab061414f4013847e0882007c00f02320352005c0d70026002c04d813089e701d427944f982ce095a27bc07903e113d60b68258824708f403c812289e701e41ff42b98486097414c4265826e09940764277824209da08fc2b904c605ac05b811f0349064e0bb819289e3016c15a40af841e02ba097c15d025d04860b981208157009c05544ef84720932090c25b057602dc09081a4848705ac03d80b68443090c11044ed833207ca275c211036105fe09e817e89d306840fa44e7845a1332053c27104c2029a132c265031510fe03b80b685230a4421f810708d1139600380150111138e0f582548157080405544d585c604e418541bd837a095a269c16704a9094e1088252891f016c24740c1830a030221ec25d01a105fe08d817e84d305cc13480b680b3016414ec187018d09a612e81a482ff05fc21e8116848b00940714117822a045c1228251025a04bc1088269053a005404d42418306061420f4237897e133a08bc117048208da122c245049912ae0d081f2887b050c0bf40e781ce12aa159c1990336069a148c111021210f2060c05b018d021604280c082ff05fc23d427784be062a0cec1a500e608e40fc4191841a06420bfc10908c105d60b3827681e305b40ce40ed82d605d2028c01900a1033e06780f0819b0334076415582de0aca068c173017102fe0bf80be8037006c068414d82e6096c15d80b702aa0692093c07701f705cc05b40bb808e02ea07cc093018901f60bd814d01ba03ec148402b807602e2014c04702fe03740a680f901d2057c014802b024e01f426a4269801a134a02ac26900a90086010806689c305cc12b44df899e13040c5419d80f20672162c09b025d0af601881aa856f06140c542b58126030a159c03f017109de13b8256838306640e042b1844e0a8c10c42ad83a60aae11382a18546086a14fc0c7053709b410c422782de00e405c419d847a09640ce81f183c208140f840e1844e038205dc17d01750a3e10a84ca8323020c0fa40bb810202ea0aac073051d052e0a58190805b00b40aa80e8853305b411e8254824705b40918254852705cc116825685230374094428f847204aa0a9c1530329085616082810429032602f80c884eb05140c8417580ea02da091c28f024503ee0af80fa817f011c05f413d827a05d2112c1450329058619b805f0665035606a8160832f0454097404b80960712028c22500a209d40cb40bd82fa02f2141c21904520a9a13cc25b097509a613c829284570ac4115418f84d2063a020c041002d09ae148826a85030ab4155427b856a09ea114c2bd0451044e15e811284270b14109427985660a62078c2b701e1084e14f821284530a84109415b8506056a089c28102b503c613c811281a3034411440d581aa03c2071c0d301c5038606880e081bf034406f41a582e609520cfc2a7057a0a6a0cbc197033d008e01181a484ff0b1413f815a89bb096c13740018002026a26dc08303ed13660b38171088908a611480e089af05440ca428582b60a44142418d82a2063226ac0d501de005a269c00b04410a760698220833b0afc06dc2b50539032e0b2818a80ab065c0ce40518196036a001c05100060152268c1a10385133e0c3805f018d13360ec8234899705c4118825689930aac156828c811f08640f580b68117022c002808e84c30ad413044c782920942262c115025909b613682c5054906960cd81a4898705e40c94297858a0a5a151c25b054d0a5615d82a684eb0a541518274851f09ec15a82be84bb0974160427780ca062a132c28904b70af413240ed84b609dc07640f981ba05ec07c406585760a22031c17d010202f2004c0630012019212fc25f051d0aee15e82ba89830a1c25fc2c504d909ce1568272897b00dc07e426982ba04b20bac1750319013e027817f017d097612e82688977059405b44b9830a0312059c0330165) (q (ReplayFast.packedGroup 6 0x119a096c0ab085e042420e40a7814e0162095c4ef04b102ae055835a824b08cc11a41238466133208dc20101e102ae055836c821b132c07dc29500a902ae02f80a58012126a03fc07f09d10266003824c810f053c052404d8346021a021c2390155005e021804d002d025e10084c6800b025c04c800481f3024407140f1834203c407bc239095503ce0d0819081e309a403981f481d307640d840a385320b0414080c48017002c051400580160012003c00b000d005e005801681cb085414c40cf819e03b2052c24704a5028e1078149000e093a050c16501420adc05180a50a0e12e2050c165050e0a2425f825b0972028405b400d82c60032071c143032d037e0a2818e81b70a9425f84f080df01bc10c40d9846e0a9206bc1df0469034e12d82a7008100ae0b5802a8017034c06b800b029204b2067c25b054e0222032c06502b2048a062c209043102f60ee807080cb0a64032804a808b024c02240b583a20d5a055c115028204aa053c26d00810226103821880c7058c1324045830a029c062401381b609c2003c007002500a60038028802f001c00b404183a6086a006c13700190016003804500810006002800080c3090c2074053819e09fa028c279054d012e0b181370315001e00380508033054407440158416092a008c16f01ee02e2006c4bd09820ada003c0630032001c025800d0592042417a400d8022003403080150136066c0298093058e016c0ff849880a7125402d805f0595012e02582010032001c16a82fb03a6016c0c28053018d012e159804b03b202aa025c2db05f6081c2594019809603ec00380b503360054006809b00320bbc17682d905ca02240f0818501b203e4254826f039608a205ac04b017a001c0cc80ab05f20bec16d81d1040e059c10b828f054e0bcc15d804704ae077c05a40ab800e02ac0e880df0442017c16e40df83a2001c06c822100be0c5a06cc20700a612f2055c18506560b8403ac207012608fa037c4c9031501560e8821a8067077c017806e800f00cc0ef8007028a0654003c50b0566080418d8033000e082c191823d064a012c16f8079033d00ce02a80330156064c03a810d020e0c3203ac07505fd02ae0198055060a041c189407582060c02019c05509ae0054006801100660b7c17b806100b6026c24a80930649015611282ce80a709b410b4007833606640e7800700ea01540e982d5034e0844105805305a6139c0784055802a003402a80aa815b051409782748157001c05e807505d2012c19282df06260bdc0c3850e80eb01d4285831a80eb0054006805582a609d40a2815d0589014e0e982c6800f073c10e800700aa07440e982d100a6038c18380ab061e037c26182eb05c20054003813d010e0c7403a80d9093902ae0e781d305a2130c175805305c20be4046831d01da098c25f84cf062902360bb814a80a7130c0038011005e064c029405583a20c82028c05505ae0144185822502220c9a02ac225064e059c02a808d00c60b8c05582610516062a055c0ad033606640ef81ab0156069a046c051044a0c9c03184d480a30144071843c80ab060c18c4051835203cc08d80e5044a0c9c0568015000e018c04681e300aa014404380bf05ae042418c40518332014424f405580c60234112832705c604dc08d8167015a015411c812504f6069202ac19900aa082c0fc405584160152046c11b015a087400a8007043e0cbc124808d047a128a0d4c225064e0c4408780e305ad02f60cc81dd0092070a019c211006502b6056806305c601cc0d680bc815b0bc403180ad041606a20d6c073041606b205ec32f00f202f20d6c19903e906a603182e300e60664056807503f2091c18f40bd817a0c7a0d2c2bf09a5038e0ef81bc80c7084403140b5896a06fc24940ad865e01dc171408985b20bbc04982e480c702240a9819900c6064400c82e880c7066c0448153033206b4031811b043a087c1918249047a02b41294063803202240a9831b00c60ba2044c089016a00cc181804b02220b3205ac0e3016902b605681d7096102d60198167003202d41738135056e0b920cec2a705760a62071c167011202d40ce8199006606440d2830905320a5407141a582ce04d415b811100960b220cec31f00660c2c09a82b705f902d6044819905120aec05a819d063e064414c832e833b0a3414080e383d2086a05ac28d050200640cd819905e2086c0e781a6811300cc00680e30a19015600a8007033207cc046404b83360664108802f035900ee12e81548033006401d804b00aa0cbc15c81e7087a06940ce832f016a066c00a8007033206a401782e3011201dc25341a580aa012c00c80b5033a0694250821109c90696197807704220b8a0cec04b00aa0cbc15c81df087903ee105819b0332077c0d34055841606640dd404b8032086c02a804b03320a9c12d82bb01a2138401b822d03b2071202ac03b00aa0a9c12d82bb01a206fc27040558032086a025c019043600ec0cc82a703da067419440338336066401981ac807700640cc81b904360a94153825b057603ec06881a509c200dc11681c9007607940f58213036e012c0cc84b68077066400c81b904360a9c15d84e1045a096c06880370392067402a83290076077c16941b980aa05cc0cc81b903be10f415c832f044613b20cec20b033906f60cd81990579) (ReplayFast.packedGroup 6 0x20c1e440b9841a13a205bc50b079e108415c842c8167057426740b181b2009a054c101004d027e04f84510486111204fc155091a120403d847480c30a9c04f825b00c1028e14c83f8813f0a9c04ac25b0486040420d403f85560dcc1b8803f05421412047c2ad088902260ce81f0804b00941f5408784060392042c17304b60aec27180b6810704341e84081821a0fda01cc1bb00721032033c06706f901f60e7837680eb076c268403180620582032c01f0781010e1088250807705cc047402780ea010c051804300ea019401d845b004e002c22e402783e2078401382a6807701f4036803a80fb010c20a851106cd0196021845e8077010c01d845902a601d201dc0430882105403a809d00ca0f9c01d845b08be014c078845c80cb010c20a818500ea027422f805308ba083c041806508b608c40ba810b026602cc21c406581e601d2023c02f0179010e03a815300ea010c023808102f6053c03280bb07d2021c232808908cd019609680f9010e01942324047882e021c20d841d03e20a9c15d84d309f208e4116807d008d0196101841706d202a40424053830a059c10181f1034a08fc15282a70216025415d813b09a613e413e823b01ea014a021c07500860194040c185029e038c0488251040208fa032c065010e1192032c44308ce07c415382bb02e208e403280468087105c0218081083a07c415382bb09f2027c116809b0831010e203841706a204b40218081810e106a021c20303e20ac415383cb057605f4040804309a502b6288836a80eb01d428583a5082a117c10380930536000402d836680eb142c20a8459030a0e9403a845e810b030c13680848157074c1b440a983460da2051c15308b1023615d808c8023096c15d80108137077411a408d841603da008c01109f102260a881f0810b074c10b406d83ba0492035c187019101960a3824c80a3077c275400582920014058403180ba016c1c6402987860e641d783c70366133c137822903c200541e2401f8a1600641128029040e022415284bf003e108c20c842b004305b409b80208053120c23e8065002a122a00fc4bd0142118a00ac007002900060c980008033006400f81d70052022415282a7097e0aec25e816709a608e40e88159049a060c27d402982ce052c014401f803e0064018812d040e12cc10c82a5054e12fc15d84bd00a20d4408884f909a61014105822d047201f40514051840e0864157825f03060142018c1d7006201ac1038219054e0aec06b84f880d7052c20e804b02ce0adc22f8139024d01461038219054e0aec0b384d3031608e4099824c8063060c0b38029831604cc126823901f6134a00fc01f003200a4018820704320a9415384bf057612f40e14031821a0f92014c01f003200a404482a704b6014428581be8053014401d8410804b132c1ee401f8032007c1038219054a0a5c0d981d103960a0a010c18300dd007e02a82a7003e041406e8020803f107402883ee8033006400f80690346029200fc069025a081c0ea8217054a12fc0c9801f02f206340ea802502b2041c0e24025840e075406d8216803f01a400184f1037900660188029003e00640be80e30a1a0094007809a803300641038219054a0a9c25f825b057613f40e78075056a055c02b850904b602e401b81df00d9019e1a5815506c900c609e80298062007c01484c3040e07440e080a1035900c600f8029098604342294029803e089400c820704320a9c12d82bb0362142200cc1c907f500060a280df015a0004122824d01c200c400c4021854a0a9c25f825b099e073200fc129011a007c010819f0052011e0a18197048a1312013c1b3045100860558467008e021421785030231007e04681290372067c10382190552098415382a5022a05ec010814d0266007a010c3e901420f3a00fc2bb04b605ec27080d1045a06dc01b821301fa03bc0fe80a9004e01ac0338021003e04c2046c08d025304a40c981e3017e067a0f1c1930373119c06c842e825304a40c9820704320a9c12d81b9027e028407683e8833f0da40508354827f1084050845881b3036402a411980be0462094c055054e096c0c983fb01da11e2093c0290875037615d811502f6049c06e813f033e04a2093c17b07b2050c09341d7851a0a0402a41cf86c205541a3415982b2101a0e6c3d301da109a0e5c1fb0399072601d84528143061c03a405182ca0614050821900de014411f418f831e05620e2c1590805070e26583c883830a3c20541bf81da0554204418f83aa063a06bc22d01ad06f624881bb807a13fa04fc4cb080d014604f80508357074c0d54065826e01920dcc3cf01da10820d8c15501da11120d6c44302b2118a0d5c1d106ed06a60b684d8834b059c0374151854e049e15d829302a1023e13784bf04b60aec152808e8147106c20a80a30719031606282a3024d068e02d805d082d067e11c84d281a7034c282419b82660ada0ccc2a7055e097c090419183a20df20c7c1d1067505de1bc829906e104c608a813082df0754110415f89020a6423a415d84de12fc143812182ce048415b415984360a5426540f1841a03c20a8c25b02bd052e0c28183083904ae11a822d0255050611e84f4825f133c23340e98342082c074412d815608940968489021211ca096c225025903de07b8254825b04b40558511014e))) (q (q (ReplayFast.packedGroup 6 0xd62008c00f0012126c09680890022066404b82188023017c00583ec801f005c01780110056001400b800f003d00ae0028017004b00b4017800f00da0eb408083a0803f04dc0b1814b009601bc1438209097e10dc267846e802f007c002802b004a00dc00b8019021e00e201bc0250056000c00f8333002e0062012c02b003e0014012851100060cd400b818f067500ae00f8005009e006401b802b0212002c1c64037800a1444015c01f009e0064096800b006d0096006812c803f04b4002801f000602240128359021e103a012c00d0a220cf200fc005025a013c044801f004a0d64084841a804b00940564005805600b4112800f000a0eea015c2250012126c0d1802a8073000c1c540318062029201bc333066e022406c833d002e0cea00ec0a106a5005e0ec80e90342082c03f81a7003a005c268403580ba106a015c36900be0d52002c005090600ac1fd80ed04c612fc097842e80570774024842f025e09bc15d84d1038e121411681408023077402484d0800f001c007850b0056130c09f802f00560124003820704320a9c15d81dd002100ae003800f0a1600b4015802701420004210402b800e003c1038219054e096c15284bf0a1600bc0ee84bd079a03140688425006e1342007c16d000e081c10c82a70576095c116809b005d001e1128007005a142c1d8802f004e0404036839a800f00b4017806d000e0e741c883a702d2022426783b9011a09ba003c02f005a077400380490112003c26881010755003e017802d00da01d41cf4007805e00b4285806d030202240158185006a00e41008007075602cc1c34007801e001c0f9804d03ed00e610c810103320e1201ac02d070600d41cf402b805a0e340c18089005e00b41c0802b072900d6017802b8056046c10c402f805e00b4019c50b000100be0168019005e0e9c0168019005e0edc06c8032805f00b40198019006a00b400c8033030a142c01783a90766058c04483bf013204cc26f402f806602c4019802d01b200640b1802f0436022415783ab04be066c04c4035875a03640324033844a00b400c838d005a00641cb83930a160e3c1c88163030602241ca8055055e097c0c58133013100be0e883a8805b0524021402b82d60a9c13b82ae804700bc019821103be008c0d74025830a058c110821b01fe0a9c15781130576097c269811d056d007e0e981908037009c2304019813a007a002c1b50031000e0a9801b004a000c285802b089e1114002836103aa086c15382bb02da0a6412a84510472083c26d402b821a006c012850b08ea120c044800b0901006e002801b00560094016805502ce006c0158005004a00b401c8185054a0a9c15784bf0576097c06382b7026a134c27c811d045e0a1401a80ff019a08aa01cc50b0a220d7a016c51106c500160018211005e077c0028070803700ac00d834f0212101a00dc02b0a160094206802f03be014400d802d03a2039c201402b801604340158025007204042364039804a027401c810108d500ae012850b021a10d4211808908650096001803b00560094079812d03e201041bc403b804a04b415284bf0076142c01582a7057600f402c800b0156119404380268077000c015850b0842022401d403d801605da01dc0f3085900ae01580f3000500ae01d8041007600ac15284bf01820a9c15d850b08120a64207403b805600941b2803b03e204b201dc50b033a0d7a015c10f00560094096809d0072002c080836a80730224029402b804a043c0808350804b000c0248046802313e411681c68007002c0018011004a142c04f825b04d60a9c161821b03a2057a001c02501e200e400880250006015c28581a900560ae42288465030e133c07584bf04e6047c0ad40398022009407880b6805711dc013803b0539009600883e101020044285800307c20fcc0b483cf00ae0fa40c384cf053e09bc10082bb01ee028a008c0250006015c285802b030a0884063826f097e0a1c01c801102420744223403980ae0614063826f04b612ec03980d5097e0a1c01c81210a1602e404284488073061402b80c7002209ba015c0250056142c20482b90016103a015c0a9001602541538101083a07c420d40258006015c0158025018600f41a1816f07c50096015800300ae142c01f8185018e09bc25f82bb050e00e40b182b7026a0184080802480c30f5c01780bb00a100fe0158082807b043c0808344805700ac00480028057000c02b802b030a031c13784bf05760a1c0ee8167056e04cc09540398a1602a41ef402b879204041e540038066018401c81ab0006086c153825b00fa089c047802b089d000e001834707c20f3c1fb803d091d00e60308033017a00e4288803f00ce086c15c800b0321019e28882a5054e0abc25f825b04be12e425d8243019602440398067026602ba01cc039016a0a8428040bd818614441a1810d069100fe285835f06e6074401f40398072034a030c0330a16018406480bd01b6035a047c50b011d035e1b882b900160de2064c34701b60f3a030c0330192018406b80f10a22126c02f82b906d5035e288850b01520d7a030c0c90066035c00580dd00c2010206ec50b055a102206bc50b06a60ae40058358819300cc06480d701b7016c24d40d78936017c1a240c98066030e1a0810f079102f620582ad06a902ee00d802c8107) (ReplayFast.packedGroup 4 0x17c00e8077007e01e401c84cf04de096c121800b00a901e603b814f022d01de00e8017007e017c267826f04b603b4285803880230094082801080eb01d40188165004101d60b1816b004901ce00d8109006100d603b8034808b081409b8079008901c626780068007000c120406f800613ca014c0030051019e001829080cb000c1cc406180060e8a02fc00306dd0176001841e80b3000c1d7405780060dea02ac00306fd014e00183c480a3000c243404f800611c2026c00308ad012e00184008093000c244404780060f52021c003085101060018430807f000c1ae403d80060ef201dc003089900e60018374806f000c1da4035800611fa018c00308f500be00183888057000c209402780061152012c00307f9008600183f4803f000c1ff401d80060d3200cc00307b5005e001833e8023000c1f8400f800611ca003c00308d100160bf80038a160014013800f0006001c017800500da0404225400f8006001c002822508f1000e0028027001e04240028027000604b400e83388007000c0028027001e0424002802706a603640918372801f00141128371014e1082002c0050022003c067814b00c5003e008800f000a006400b812d00da0fbc08083e4802f00341038021079500460028025000a00c4096800909360044044800b006a)) (q (ReplayFast.packedGroup 3 0x3600d81010075000e01680030266045c00181330132007404584a4800700442858017000601d400684df0069005e01e80410062005c07640118a1600840238225004a00b401780110032012c022801f028e0262014c02900c201640198103001500ce019803d02020162014c02900da01640c9800b021200f2004c00900b900d6021806500c6011a006c00d0035005e26e8070800b0014005c50b00be002c02b8183007200b400b813702c6137c01f400b8986002a00ec01d005e00dc03d8052803b01bc01a802080130624002807300b606240348009026e125c0a38066801b00340168058801b0174006800e8017) (ReplayFast.packedGroup 2 0xa8225000200b4002800b0052001c08480088003142c01180110002130c01480070006009c080804e8007000c015810100b9000e0068045000604040264007808201440248031000e024c11e84f7002601aa001c00f009e011402e4001800600040a48195000500460c980bf0005))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10717 : (runProg 5 (evenMask 217) (s10717,get4 s10717 0) p10717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  intro h16 h39 h46 h62 h63 h64 h80 h88 h91 h100 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u91 Z1592 91) 93) 127)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u123 := (R u127 (R u124 (R u91 Z3032 91) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u24 := (R (R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88) u128 128)
  have u52 := (R (R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116) u128 128)
  have u59 := (R (R (R (R (R Z7488 u16 16) u64 64) u80 80) u123 123) u128 128)
  have u51 := (R u59 (R u52 (R u49 Z2577 49) 52) 59)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u110 := (R u111 (R u109 Z2313 109) 111)
  have u105 := (R u111 (R u109 Z2318 109) 111)
  have u101 := (R u111 (R u109 Z2319 109) 111)
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u55 := (R u119 Z2787 119)
  have u117 := (R u127 (R u120 (R u119 Z2815 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2818 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2822 119) 120) 127)
  have good : Claims4 f s10717 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2242,(R (R Z5178 u107 107) u112 112),(R u65 Z19 65)⟩,⟨Z497,Z3591,Z5718,Z497⟩,⟨(R u24 Z1203 24),(R Z4260 u87 87),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1552 u126 126),(R Z4904 u79 79),(R Z1552 u126 126),(R Z1552 u126 126)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z5236 u79 79),(R u65 Z126 65)⟩,⟨Z569,Z3735,(R (R Z7194 u16 16) u80 80),Z569⟩,⟨Z1323,Z4520,Z1323,Z1323⟩,⟨(R u100 Z1749 100),(R Z4960 u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨Z275,(R u124 Z2976 124),(R Z5418 u87 87),Z275⟩,⟨(R (R Z722 u77 77) u110 110),Z3878,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨(R u91 Z1442 91),(R Z4751 u79 79),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R (R Z1971 u101 101) u110 110),(R Z5023 u107 107),(R (R Z1971 u101 101) u110 110),(R (R Z1971 u101 101) u110 110)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3434,(R (R Z5516 u87 87) u112 112),(R (R Z348 u79 79) u103 103)⟩,⟨Z934,Z4088,Z934,Z934⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z4802,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u45 Z2084 45),Z5091,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2255,(R Z5209 u79 79),(R u65 Z24 65)⟩,⟨Z507,Z3615,(R (R Z5738 u107 107) u112 112),Z507⟩,⟨(R u24 Z1209 24),Z4288,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1606,(R Z4916 u112 112),Z1606,Z1606⟩⟩,⟨⟨Z173,(R u113 Z2558 113),(R (R Z5242 u79 79) u112 112),Z173⟩,⟨(R Z590 u16 16),Z3760,(R (R Z7298 u16 16) u80 80),(R Z590 u16 16)⟩,⟨Z1355,Z4596,Z1355,Z1355⟩,⟨(R u100 Z1866 100),(R Z4970 u87 87),(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨Z288,(R Z2997 u126 126),Z5436,Z288⟩,⟨(R (R Z750 u13 13) u47 47),(R Z3984 u79 79),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u124 (R u91 Z1449 91) 124),Z4759,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R (R Z1975 u101 101) u110 110),(R Z5058 u79 79),(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩⟩,⟨⟨Z353,Z3456,(R (R Z5537 u87 87) u112 112),Z353⟩,⟨(R (R Z1041 u88 88) u116 116),Z4148,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u29 Z1505 29),(R Z4815 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2151,(R Z5104 u87 87),Z2151,Z2151⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 (R u100 Z2288 100) 124),(R (R Z5216 u79 79) u107 107),(R u65 Z30 65)⟩,⟨Z512,Z3620,(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),Z512⟩,⟨(R u24 Z1218 24),(R Z4352 u112 112),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z4926 u79 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u100 Z186 100),(R u62 Z2754 62),(R (R Z5263 u79 79) u112 112),(R u100 Z186 100)⟩,⟨(R Z616 u80 80),Z3793,(R (R Z7471 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R (R (R u91 Z1412 91) u95 95) u123 123),(R (R Z4676 u107 107) u112 112),(R (R (R u91 Z1412 91) u95 95) u123 123),(R (R (R u91 Z1412 91) u95 95) u123 123)⟩,⟨(R (R u100 Z1870 100) u116 116),Z4980,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩⟩,⟨⟨Z297,(R (R u124 (R (R Z3103 u116 116) u123 123) 124) u128 128),Z5457,Z297⟩,⟨(R u113 (R u65 Z866 65) 113),Z4016,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1457 124),(R (R Z4770 u79 79) u87 87),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u39 Z2032 39),(R Z5064 u79 79),(R u39 Z2032 39),(R u39 Z2032 39)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3463,(R (R Z5567 u87 87) u112 112),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1091 u87 87) u117 117),(R Z4172 u112 112),(R (R Z1091 u87 87) u117 117),(R (R Z1091 u87 87) u117 117)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z4827,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2159 u46 46),(R (R Z5110 u87 87) u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z5226 u79 79) u87 87),(R u1 Z45 1)⟩,⟨(R u91 Z546 91),Z3691,(R (R Z7073 u16 16) u80 80),(R u91 Z546 91)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z4404 u87 87) u112 112),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4932 u79 79) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨Z261,Z2946,(R Z5327 u87 87),Z261⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z3873,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1430,Z4738,Z1430,Z1430⟩,⟨Z1936,Z5005,Z1936,Z1936⟩⟩,⟨⟨Z308,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z5510 u87 87),Z308⟩,⟨Z894,Z4052,Z894,Z894⟩,⟨(R u29 Z1473 29),(R Z4777 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u120 (R u100 Z2068 100) 120),(R Z5082 u107 107),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩⟩,⟨⟨Z475,Z3555,(R Z5602 u107 107),Z475⟩,⟨(R Z1142 u88 88),(R Z4220 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u93 Z1529 93),Z4852,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2186 u105 105),Z5141,(R Z2186 u105 105),(R Z2186 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2243,(R Z5193 u79 79),(R u65 Z20 65)⟩,⟨Z498,Z3595,(R Z5719 u107 107),Z498⟩,⟨(R u24 Z1204 24),Z4264,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u29 Z1555 29),Z4906,(R u29 Z1555 29),(R u29 Z1555 29)⟩⟩,⟨⟨(R u65 Z127 65),(R u49 Z2528 49),(R Z5238 u79 79),(R u65 Z127 65)⟩,⟨Z575,Z3756,(R (R Z7199 u16 16) u80 80),Z575⟩,⟨Z1330,Z4528,Z1330,Z1330⟩,⟨Z1756,(R Z4961 u112 112),Z1756,Z1756⟩⟩,⟨⟨Z282,(R u124 Z2986 124),(R Z5420 u87 87),Z282⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z3879,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z4753,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R (R Z1972 u101 101) u110 110),(R Z5024 u112 112),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z3451,(R Z5533 u87 87),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,⟨(R (R Z985 u87 87) u115 115),(R Z4104 u112 112),(R (R Z985 u87 87) u115 115),(R (R Z985 u87 87) u115 115)⟩,⟨(R u29 Z1501 29),Z4804,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2136,Z5093,Z2136,Z2136⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 (R u100 Z2282 100) 124),(R Z5211 u79 79),(R u65 Z26 65)⟩,⟨Z508,Z3616,(R Z5796 u107 107),Z508⟩,⟨(R u24 Z1212 24),(R Z4296 u112 112),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4922 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩⟩,⟨⟨Z179,(R (R (R u52 (R (R Z2653 u36 36) u51 51) 52) u56 56) u60 60),(R Z5259 u79 79),Z179⟩,⟨(R Z591 u16 16),Z3762,(R (R Z7403 u16 16) u80 80),(R Z591 u16 16)⟩,⟨Z1356,(R Z4600 u107 107),Z1356,Z1356⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z4972 u87 87),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩⟩,⟨⟨Z289,(R (R u124 (R (R Z3099 u116 116) u123 123) 124) u128 128),(R Z5437 u107 107),Z289⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z3996 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1452 124),Z4761,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u39 Z1978 39),(R (R Z5059 u79 79) u87 87),(R u39 Z1978 39),(R u39 Z1978 39)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3458,(R Z5552 u87 87),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1044 29),Z4156,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u29 Z1506 29),(R Z4819 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2152,(R Z5106 u87 87),Z2152,Z2152⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R Z5217 u79 79) u112 112),(R u65 Z31 65)⟩,⟨Z519,Z3635,(R (R Z7015 u64 64) u128 128),Z519⟩,⟨(R Z1278 u27 27),(R Z4380 u87 87),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R Z4928 u79 79),(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R u100 Z187 100),(R u120 Z2776 120),(R Z5278 u79 79),(R u100 Z187 100)⟩,⟨(R Z617 u80 80),Z3854,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R Z617 u80 80)⟩,⟨Z1413,(R Z4734 u79 79),Z1413,Z1413⟩,⟨(R u45 (R u39 Z1873 39) 45),Z4982,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩⟩,⟨⟨Z298,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R Z5458 u107 107),Z298⟩,⟨(R u113 (R u65 Z872 65) 113),Z4024,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1458 124),(R Z4771 u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u39 Z2039 39),(R (R Z5067 u79 79) u107 107),(R u39 Z2039 39),(R u39 Z2039 39)⟩⟩,⟨⟨Z459,Z3465,(R (R (R Z5572 u87 87) u107 107) u112 112),Z459⟩,⟨Z1095,(R Z4196 u79 79),Z1095,Z1095⟩,⟨(R u62 (R u29 Z1510 29) 62),Z4829,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2183 u105 105) u110 110),Z5116,(R (R Z2183 u105 105) u110 110),(R (R Z2183 u105 105) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z5228 u79 79) u87 87),(R u65 Z71 65)⟩,⟨(R (R Z560 u79 79) u107 107),Z3708,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R (R Z560 u79 79) u107 107)⟩,⟨Z1307,Z4428,Z1307,Z1307⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4953,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨Z262,(R u62 Z2952 62),(R (R Z5334 u87 87) u107 107),Z262⟩,⟨(R (R Z718 u77 77) u80 80),Z3874,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1437 u27 27) u60 60),Z4742,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z1937,(R Z5006 u107 107),Z1937,Z1937⟩⟩,⟨⟨(R u39 Z309 39),Z3318,(R Z5512 u87 87),(R u39 Z309 39)⟩,⟨Z906,(R Z4056 u79 79),Z906,Z906⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z4778 u79 79) u107 107),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u100 Z2069 100),(R Z5083 u112 112),(R u100 Z2069 100),(R u100 Z2069 100)⟩⟩,⟨⟨Z478,Z3566,(R Z5603 u112 112),Z478⟩,⟨(R Z1143 u88 88),(R (R Z4232 u79 79) u107 107),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u93 Z1531 93),(R Z4854 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u59 Z2203 59),(R Z5142 u107 107),(R u59 Z2203 59),(R u59 Z2203 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2246,(R (R Z5194 u79 79) u87 87),(R u65 Z21 65)⟩,⟨Z504,Z3596,(R Z5732 u107 107),Z504⟩,⟨(R u24 Z1206 24),Z4272,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u29 Z1556 29),(R Z4907 u87 87),(R u29 Z1556 29),(R u29 Z1556 29)⟩⟩,⟨⟨(R u65 Z128 65),(R u49 Z2532 49),(R Z5240 u79 79),(R u65 Z128 65)⟩,⟨Z581,Z3758,(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),Z581⟩,⟨Z1333,(R Z4532 u107 107),Z1333,Z1333⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R Z4966 u87 87),(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩⟩,⟨⟨Z284,(R u124 Z2987 124),Z5432,Z284⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z3881,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u124 (R u91 Z1446 91) 124),(R Z4754 u87 87),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R Z1973 u101 101),(R Z5037 u112 112),(R Z1973 u101 101),(R Z1973 u101 101)⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z3452,(R Z5535 u87 87),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,⟨Z989,(R Z4124 u79 79),Z989,Z989⟩,⟨(R u29 Z1503 29),Z4806,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2146,(R Z5096 u107 107),Z2146,Z2146⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u100 Z2283 100),(R Z5213 u79 79),(R u65 Z27 65)⟩,⟨Z509,Z3618,(R (R Z6785 u16 16) u80 80),Z509⟩,⟨(R u24 Z1213 24),(R Z4316 u87 87),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R Z4923 u79 79) u87 87),(R (R (R Z1653 u80 80) u88 88) u95 95),(R (R (R Z1653 u80 80) u88 88) u95 95)⟩⟩,⟨⟨Z184,Z2734,(R Z5261 u79 79),Z184⟩,⟨Z605,Z3763,(R (R Z7445 u16 16) u80 80),Z605⟩,⟨(R (R (R u91 Z1408 91) u95 95) u123 123),(R Z4604 u112 112),(R (R (R u91 Z1408 91) u95 95) u123 123),(R (R (R u91 Z1408 91) u95 95) u123 123)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z4973 u87 87) u107 107),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩⟩,⟨⟨Z291,(R (R u124 (R (R Z3100 u116 116) u123 123) 124) u128 128),(R Z5438 u112 112),Z291⟩,⟨(R u49 (R u1 Z849 1) 49),Z4000,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 Z1454 124),(R Z4763 u112 112),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R Z5060 u79 79),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3460,(R (R Z5553 u87 87) u107 107),(R (R Z403 u80 80) u88 88)⟩,⟨Z1065,Z4164,Z1065,Z1065⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z4820 u87 87) u107 107),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2156,(R Z5108 u87 87),Z2156,Z2156⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z5222 u79 79) u87 87),(R u65 Z32 65)⟩,⟨Z525,Z3639,(R (R Z7053 u16 16) u80 80),Z525⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z4388 u87 87),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R Z4930 u79 79),(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R (R Z5279 u79 79) u107 107),(R u1 Z206 1)⟩,⟨Z671,Z3861,(R (R Z7747 u64 64) u128 128),Z671⟩,⟨Z1424,Z4736,Z1424,Z1424⟩,⟨Z1924,(R Z4986 u112 112),Z1924,Z1924⟩⟩,⟨⟨Z299,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z5489 u112 112),Z299⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4028 u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1459 124),(R Z4773 u79 79),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2045,(R (R Z5068 u79 79) u112 112),Z2045,Z2045⟩⟩,⟨⟨Z471,Z3495,Z5599,Z471⟩,⟨(R u24 Z1099 24),(R (R Z4200 u79 79) u87 87),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u93 Z1527 93),(R Z4833 u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2184 u105 105) u110 110),(R Z5122 u112 112),(R (R Z2184 u105 105) u110 110),(R (R Z2184 u105 105) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u113 Z2509 113),(R (R (R Z5229 u79 79) u87 87) u107 107),(R u65 Z118 65)⟩,⟨Z565,Z3710,(R (R Z7188 u16 16) u80 80),Z565⟩,⟨Z1311,Z4436,Z1311,Z1311⟩,⟨(R Z1735 u36 36),Z4955,(R Z1735 u36 36),(R Z1735 u36 36)⟩⟩,⟨⟨Z263,(R u62 Z2965 62),(R (R Z5335 u87 87) u112 112),Z263⟩,⟨(R (R (R Z720 u77 77) u80 80) u110 110),Z3875,(R (R (R Z720 u77 77) u80 80) u110 110),(R (R (R Z720 u77 77) u80 80) u110 110)⟩,⟨(R u91 Z1440 91),Z4744,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z1940,(R Z5007 u112 112),Z1940,Z1940⟩⟩,⟨⟨(R u39 Z310 39),Z3337,(R Z5514 u87 87),(R u39 Z310 39)⟩,⟨Z920,(R Z4068 u87 87),Z920,Z920⟩,⟨(R u93 Z1485 93),(R (R Z4779 u79 79) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u120 Z2072 120),(R Z5088 u87 87),(R u120 Z2072 120),(R u120 Z2072 120)⟩⟩,⟨⟨Z491,Z3582,(R Z5619 u107 107),Z491⟩,⟨(R Z1145 u88 88),(R (R Z4236 u79 79) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u93 Z1532 93),Z4869,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u59 Z2205 59),(R Z5143 u112 112),(R u59 Z2205 59),(R u59 Z2205 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2249,(R (R Z5208 u79 79) u87 87),(R u65 Z23 65)⟩,⟨Z506,Z3614,(R Z5733 u112 112),Z506⟩,⟨(R u24 Z1207 24),Z4280,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u29 Z1567 29),Z4914,(R u29 Z1567 29),(R u29 Z1567 29)⟩⟩,⟨⟨Z141,(R u113 Z2557 113),(R (R Z5241 u79 79) u107 107),Z141⟩,⟨(R Z588 u16 16),Z3759,Z7265,(R Z588 u16 16)⟩,⟨Z1354,(R Z4536 u112 112),Z1354,Z1354⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z4968 u87 87),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩⟩,⟨⟨Z287,(R u124 Z2988 124),Z5434,Z287⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z3976,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u124 (R u91 Z1448 91) 124),Z4757,(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R (R Z1974 u101 101) u110 110),(R (R Z5042 u107 107) u112 112),(R (R Z1974 u101 101) u110 110),(R (R Z1974 u101 101) u110 110)⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z3454,(R (R Z5536 u87 87) u107 107),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨(R u52 Z1005 52),Z4128,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z4813 u87 87),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2150,(R Z5102 u87 87),Z2150,Z2150⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z2284 124),(R Z5215 u79 79),(R u65 Z28 65)⟩,⟨Z511,Z3619,(R (R Z6886 u16 16) u80 80),Z511⟩,⟨(R u24 Z1215 24),Z4336,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R (R Z1654 u88 88) u95 95) u128 128),(R Z4924 u79 79),(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R (R Z1654 u88 88) u95 95) u128 128)⟩⟩,⟨⟨(R u100 Z185 100),(R u62 Z2742 62),(R (R Z5262 u79 79) u107 107),(R u100 Z185 100)⟩,⟨(R Z614 u80 80),Z3764,(R (R Z7450 u16 16) u80 80),(R Z614 u80 80)⟩,⟨(R (R (R u91 Z1409 91) u95 95) u123 123),(R Z4656 u112 112),(R (R (R u91 Z1409 91) u95 95) u123 123),(R (R (R u91 Z1409 91) u95 95) u123 123)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z4974 u87 87) u112 112),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩⟩,⟨⟨Z293,(R (R u124 (R Z3101 u123 123) 124) u128 128),Z5455,Z293⟩,⟨(R u49 (R u1 Z850 1) 49),Z4008,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u124 Z1455 124),(R Z4769 u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2030,(R Z5062 u79 79),Z2030,Z2030⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3462,(R (R Z5566 u87 87) u107 107),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1076 93),(R Z4168 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u29 Z1508 29),(R (R Z4821 u87 87) u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2158 u46 46),(R (R Z5109 u87 87) u107 107),(R Z2158 u46 46),(R Z2158 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z5224 u79 79) u87 87),(R u65 Z34 65)⟩,⟨(R u91 Z541 91),Z3680,(R (R Z7071 u16 16) u80 80),(R u91 Z541 91)⟩,⟨(R u93 Z1287 93),(R (R Z4400 u87 87) u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4931 u79 79) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨Z247,(R (R (R Z2942 u105 105) u123 123) u125 125),(R (R Z5292 u79 79) u107 107),Z247⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z3868,(R (R Z7753 u64 64) u128 128),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1425,(R Z4737 u87 87),Z1425,Z1425⟩,⟨Z1934,Z5003,Z1934,Z1934⟩⟩,⟨⟨Z300,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z5494 u107 107) u112 112),Z300⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4032 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1468 29),(R Z4775 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2056 u36 36) u56 56),Z5073,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩⟩,⟨⟨Z472,Z3517,Z5601,Z472⟩,⟨(R u24 Z1111 24),(R Z4212 u79 79),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u93 Z1528 93),Z4850,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2185 u105 105) u110 110),Z5139,(R (R Z2185 u105 105) u110 110),(R (R Z2185 u105 105) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u113 Z2518 113),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u65 Z125 65)⟩,⟨Z568,Z3733,(R (R Z7192 u16 16) u80 80),Z568⟩,⟨Z1317,(R Z4452 u112 112),Z1317,Z1317⟩,⟨(R Z1736 u36 36),Z4959,(R Z1736 u36 36),(R Z1736 u36 36)⟩⟩,⟨⟨Z267,(R u124 Z2975 124),(R Z5368 u112 112),Z267⟩,⟨(R (R (R Z721 u77 77) u80 80) u110 110),Z3876,(R (R (R Z721 u77 77) u80 80) u110 110),(R (R (R Z721 u77 77) u80 80) u110 110)⟩,⟨(R u91 Z1441 91),(R Z4746 u112 112),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z1943,Z5022,Z1943,Z1943⟩⟩,⟨⟨(R u39 Z320 39),Z3339,(R (R Z5515 u87 87) u107 107),(R u39 Z320 39)⟩,⟨Z932,Z4080,Z932,Z932⟩,⟨(R u93 Z1493 93),Z4800,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z5089,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩⟩,⟨⟨Z492,Z3589,(R Z5633 u112 112),Z492⟩,⟨(R u24 Z1151 24),Z4256,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u93 Z1534 93),(R Z4884 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u59 Z2209 59),(R Z5173 u112 112),(R u59 Z2209 59),(R u59 Z2209 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10717 ok10717)
